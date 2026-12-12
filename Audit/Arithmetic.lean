import BQL

/-! A check on the strength of the concrete NT of pp. 1–2 and the Curry
argument on pp. 9–10, followed by the box construction on p. 37. -/
namespace PaperAudit.Arithmetic
open BQL Formula Truth Encoding

/- Build a primitive recursive program d which, on the index of any unary
program f, computes the code of T(f(index f)) → ⊥. Apply it to its own index. -/
private def plus : PR 2 := .recu (.proj 0) (.comp .succ (fun _ => .proj 0))
private theorem plus_run (xs : Fin 2 → Nat) : plus.run xs = xs 0 + xs 1 := by
  change Nat.rec (motive := fun _ => Nat) (xs 1) (fun _ r => r+1) (xs 0) = _
  generalize xs 0 = x
  induction x with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add ..).symm

private def succ (x : PR n) : PR n := .comp .succ (fun _ => x)
private def double (x : PR n) : PR n := .comp plus (fun _ => x)
private theorem double_run (p : PR n) (xs : Fin n → Nat) : (double p).run xs = 2 * p.run xs := by
  unfold double
  rw [PR.run,plus_run]
  change p.run xs + p.run xs = _
  omega

private theorem rec_succ {a : Nat} {f : Nat → Nat → Nat} {k y : Nat}
    (h : Nat.rec (motive := fun _ => Nat) a f k = y) :
    Nat.rec (motive := fun _ => Nat) a f (k+1) = f k y := congrArg (f k) h

private def pairing : PR 2 := .recu (succ (double (.proj 0))) (succ (succ (double (.proj 0))))
private theorem pairing_run (xs : Fin 2 → Nat) : pairing.run xs = pair (xs 0) (xs 1) := by
  unfold pairing
  rw [PR.run]
  generalize xs 0 = x
  induction x with
  | zero =>
    simp only [succ,PR.run,double_run,pair]
    rfl
  | succ x ih =>
    refine (rec_succ ih).trans ?_
    simp only [succ,PR.run,double_run,pair]
    rfl

private def const {n : Nat} : Nat → PR n
  | 0 => .comp .zero Fin.elim0
  | k+1 => succ (const k)
private theorem const_run (k) (xs : Fin n → Nat) : (const k).run xs = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private def pairP (x y : PR n) : PR n := .comp pairing (extend (fun _ => y) x)
private theorem pairP_run (x y : PR n) (xs : Fin n → Nat) :
    (pairP x y).run xs = pair (x.run xs) (y.run xs) := by
  unfold pairP
  rw [PR.run,pairing_run]
  rfl

private def unary (f x : PR n) : PR n :=
  pairP (const 1) (pairP (const 1) (pairP f (pairP x (const 0))))

private def num : PR 1 := .recu (const (Godel.term (zeroTerm : ATerm 0)))
  (unary (const (Godel.program .succ)) (.proj 0))

private theorem num_run (xs : Fin 1 → Nat) : num.run xs = Godel.term (numeral (xs 0)) := by
  unfold num
  rw [PR.run]
  generalize xs 0 = k
  induction k with
  | zero => exact const_run _ _
  | succ k ih =>
    refine (rec_succ ih).trans ?_
    simp only [unary,pairP_run,const_run,PR.run]
    rfl

private def diagonal : PR 1 :=
  pairP (const 6) (pairP (pairP (const 3) (pairP (unary (.proj 0) num) (const 0)))
    (const (Godel.formula (bot : AFml 0))))

private def self (f : PR 1) : ATerm 0 := .app f (fun _ => numeral (Godel.program f))
private def sentence (f : PR 1) := imp (truthOf (self f)) bot

private theorem diagonal_run (f : PR 1) :
    diagonal.run (fun _ => Godel.program f) = Godel.formula (sentence f) := by
  simp only [diagonal,pairP_run,const_run,unary,num_run,PR.run]
  rfl

/- Check numeralwise representability using just the defining equations
and the equality axioms of NT. -/
private theorem instantiate (a : AFml n) (h : NT a.quantify) (ts : Fin n → ATerm 0) :
    Proves NT (a.subst ts) := by
  induction n with
  | zero =>
    have e : ts = Term.var := funext (fun i => i.elim0)
    rw [e,subst_var]
    exact .global h
  | succ n ih =>
    let xs := fun i : Fin n => ts i.succ
    have hh := Derivation.allE (ts 0) (ih (all a) h xs)
    change Proves NT ((a.subst (up xs)).inst (ts 0)) at hh
    rwa [Canonical.inst_closed,show extend xs (ts 0) = ts from
      funext (fun i => Fin.cases rfl (fun _ => rfl) i)] at hh

private theorem instanceOf {a : AFml n} (h : Schema a) (ts : Fin n → ATerm 0) :
    Proves NT (a.subst ts) := by
  have ax := NT.ax _ h
  rw [close_eq] at ax
  have p := instantiate _ ax (fun i => ts i.rev)
  simpa only [subst_comp,Term.bind,Fin.rev_rev] using p

private theorem substEqual (x y : ATerm n) (ts : Fin n → ATerm 0) :
    (equal x y).subst ts = equal (x.bind ts) (y.bind ts) :=
  congrArg (atom (L := ArithmeticLanguage) (n := 2) .eq) (Identity.map_two (Term.bind ts) x y)

private abbrev Same (x y : ATerm 0) := Proves NT (equal x y)
private theorem same (x : ATerm 0) : Same x x := by
  simpa only [substEqual] using instanceOf .refl (fun _ => x)
private theorem swap {x y : ATerm 0} (h : Same x y) : Same y x :=
  .impE (j := none) trivial h (by simpa only [subst,substEqual] using instanceOf .symm (extend (fun _ => y) x))
private theorem chain {x y z : ATerm 0} (h : Same x y) (g : Same y z) : Same x z :=
  .impE (j := none) trivial (.andI h g) (by simpa only [subst,substEqual] using instanceOf .trans (extend (extend (fun _ => z) y) x))

private def append (xs ys : Fin k → ATerm 0) (i : Fin (k+k)) : ATerm 0 :=
  if h : i.val < k then xs ⟨i,h⟩ else ys ⟨i.val-k,by omega⟩
private theorem appendL (xs ys : Fin k → ATerm 0) (i : Fin k) : append xs ys (i.castAdd k) = xs i := by
  simp [append,Fin.castAdd,i.isLt]
private theorem appendR (xs ys : Fin k → ATerm 0) (i : Fin k) : append xs ys (i.natAdd k) = ys i := by
  simp only [append,Fin.natAdd,dif_neg (show ¬ k + i.val < k by omega)]
  exact congrArg ys (Fin.ext (show k + i.val - k = i.val by omega))

private theorem tupleProof (xs : Fin k → AFml n) (ts : Fin n → ATerm 0)
    (h : ∀ i, Proves NT ((xs i).subst ts)) : Proves NT ((andTuple xs).subst ts) := by
  apply conjunction_intro (P := fun x => Proves NT (x.subst ts)) .topI
    (fun p q => .andI p q) (xs := List.ofFn xs)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i

private theorem congruence (f : PR k) {xs ys : Fin k → ATerm 0} (h : ∀ i, Same (xs i) (ys i)) :
    Same (.app f xs) (.app f ys) := by
  have p := instanceOf (.congr f) (append xs ys)
  simp only [functionCongruence,subst,substEqual,Term.bind,appendL,appendR] at p
  refine Derivation.impE (j := none) trivial ?_ p
  apply tupleProof
  intro i
  simpa only [substEqual,Term.bind,appendL,appendR] using h i

private theorem equation {x y : ATerm n} (eq : Equation x y) (ts : Fin n → ATerm 0) :
    Same (x.bind ts) (y.bind ts) := by
  rw [Same,← substEqual]
  exact instanceOf (.defining eq) ts

private theorem bindZero (σ : Fin n → ATerm 0) : (zeroTerm : ATerm n).bind σ = zeroTerm :=
  const_bind _ _

private theorem bindExtend (ts : Fin k → ATerm n) (t : ATerm n) (σ : Fin n → ATerm 0) :
    (fun i => (extend ts t i).bind σ) =
      extend (fun i => (ts i).bind σ) (t.bind σ) :=
  funext (fun i => Fin.cases rfl (fun _ => rfl) i)

private theorem numExtend (xs : Fin n → Nat) (x : Nat) :
    (fun i => numeral (extend xs x i)) = extend (fun i => numeral (xs i)) (numeral x) :=
  funext (fun i => Fin.cases rfl (fun _ => rfl) i)

theorem evaluates (p : PR n) (xs : Fin n → Nat) :
    Proves NT (equal (.app p (fun i => numeral (xs i))) (numeral (p.run xs))) := by
  induction p with
  | zero =>
    have e : (fun i => numeral (xs i)) = Fin.elim0 := funext (fun i => i.elim0)
    rw [e]
    exact same zeroTerm
  | succ =>
    have e : (fun i => numeral (xs i)) = (fun _ => numeral (xs 0)) := by
      funext i
      exact congrArg (fun j => numeral (xs j)) (Subsingleton.elim _ _)
    rw [e]
    exact same _
  | proj i => exact equation (.proj i) (fun j => numeral (xs j))
  | comp f g ih ig =>
    exact chain (equation (.comp f g) (fun i => numeral (xs i)))
      (chain (congruence f (fun j => ig j xs)) (ih (fun j => (g j).run xs)))
  | @recu n b s ib is =>
    let ys : Fin n → Nat := fun i => xs i.succ
    suffices ∀ k, Same (.app (.recu b s) (extend (fun i => numeral (ys i)) (numeral k)))
        (numeral ((PR.recu b s).run (extend ys k))) by
      have v := this (xs 0)
      rwa [← numExtend,show extend ys (xs 0) = xs from funext (fun i => Fin.cases rfl (fun _ => rfl) i)] at v
    intro k
    induction k with
    | zero =>
      have e := equation (.base b s) (fun j => numeral (ys j))
      simp only [Term.bind,bindExtend,bindZero] at e
      exact chain e (ib ys)
    | succ k ih =>
      let zs := extend (fun i => numeral (ys i)) (numeral k)
      let r := (PR.recu b s).run (extend ys k)
      have e := equation (.step b s) zs
      simp only [Term.bind,bindExtend,bindZero] at e
      have c : Same (.app s (extend zs (.app (.recu b s) zs))) (.app s (extend zs (numeral r))) :=
        congruence s (Fin.cases ih (fun i => same (zs i)))
      have v := is (extend (extend ys k) r)
      rw [numExtend,numExtend] at v
      exact chain e (chain c v)

private theorem truthCongruence {x y : ATerm 0} (eq : Same x y) :
    Proves NT (imp (truthOf x) (truthOf y)) :=
  .impI (.impE (j := none) trivial (.andI (eq.add _) Derivation.here)
    (by simpa only [subst,substEqual] using instanceOf .truthCongr (extend (fun _ => y) x)))

private theorem tbInstance (x : AFml 0) :
    Proves NT (iffF (truthOf (numeral (Godel.formula x))) x) := .global (.ax _ (.tarski x))

/-- A concrete fixed point of the Curry conditional, with no diagonal axiom. -/
theorem curryFixedPoint : ∃ c : AFml 0,
    let x := truthOf (numeral (Godel.formula c))
    Proves NT (iffF x (imp x bot)) := by
  have eq := evaluates diagonal (fun _ => Godel.program diagonal)
  rw [diagonal_run] at eq
  have tb := tbInstance (sentence diagonal)
  have contra {a b : AFml 0} (p : Proves NT (imp a b)) :
      Proves NT (imp (imp b bot) (imp a bot)) :=
    .impI (.trans (p.add _) Derivation.here)
  exact ⟨sentence diagonal, .andI
    (.trans (.andL tb) (contra (truthCongruence (swap eq))))
    (.trans (contra (truthCongruence eq)) (.andR tb))⟩

private theorem detach {G : Theory ArithmeticLanguage 0} {a b} (p : Proves G a) (q : Proves G (imp a b)) :
    Proves G b := .impE (j := none) trivial p q

/-- These are the two sides of the disputed discharge on p. 10. -/
theorem unsafeDischarge : ∃ x : AFml 0,
    Proves NT (iffF x (imp x bot)) ∧ Proves (insert x NT) bot ∧ ¬ Proves NT (imp x bot) := by
  obtain ⟨c,h⟩ := curryFixedPoint
  let x := truthOf (numeral (Godel.formula c))
  have hx : Proves (insert x NT) x := .global (Or.inl rfl)
  have law := h.weaken (G := insert x NT) (fun _ => Or.inr) (fun _ => id)
  exact ⟨x,h,detach hx (detach hx (.andL law)),
    fun p => nonTriviality (detach (detach p (.andR h)) p)⟩

/-- Any extension with detachment and unrestricted conditional proof
derives bottom from this very same NT. -/
theorem explosion (D : Theory ArithmeticLanguage 0 → AFml 0 → Prop)
    (extendsLogic : ∀ {G a}, Proves G a → D G a)
    (mp : ∀ {G a b}, D G a → D G (imp a b) → D G b)
    (intro : ∀ {G a b}, D (insert a G) b → D G (imp a b)) : D NT bot := by
  obtain ⟨_,law,bad,_⟩ := unsafeDischarge
  have p := intro (extendsLogic bad)
  exact mp (mp p (extendsLogic (.andR law))) p

/- The further box construction on p. 37. The code of the input sentence
appears as a numeral inside the term denoting the iterated box. -/

private theorem liftNumeral (n : Nat) :
    Godel.term (numeral n).lift = Godel.term (numeral n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let wrap := fun i => pair 1 (pair 1 (pair (Godel.program .succ) (pair i 0)))
    exact congrArg wrap ih

private def omegaCode : PR 1 :=
  let args := pairP (const (pair 0 0)) (pairP num (const 0))
  let term := pairP (const 1) (pairP (const 2) (pairP (const (Godel.program BoxCode.iterate)) args))
  pairP (const 8) (pairP (const 3) (pairP term (const 0)))

private theorem omegaCode_run (a : AFml 0) :
    omegaCode.run (fun _ => Godel.formula a) = Godel.formula (omegaBox a) := by
  simp only [omegaCode,pairP_run,const_run,num_run]
  rw [← liftNumeral]
  rfl

def omegaIter : AFml 0 → Nat → AFml 0
  | x, 0 => x
  | x, n+1 => omegaBox (omegaIter x n)

private def iterate (f : PR 1) : PR 2 := .recu (.proj 0) (.comp f (fun _ => .proj 0))
private theorem iterate_run (f : PR 1)
    (hf : ∀ a, f.run (fun _ => Godel.formula a) = Godel.formula (omegaBox a))
    (a : AFml 0) (n : Nat) :
    (iterate f).run (extend (fun _ => Godel.formula a) n) = Godel.formula (omegaIter a n) := by
  change Nat.rec (motive := fun _ => Nat) (Godel.formula a) (fun _ x => f.run (fun _ => x)) n = _
  induction n with
  | zero => rfl
  | succ n ih => exact (rec_succ ih).trans (hf _)

private def quantified (g : PR 2) (a : AFml 0) : AFml 0 :=
  ex (truthOf (.app g (extend (fun _ => (numeral (coding.code a)).lift) (.var 0))))

private theorem quantified_iff (g : PR 2)
    (hg : ∀ a n, g.run (extend (fun _ => Godel.formula a) n) = Godel.formula (omegaIter a n))
    (w : standard.W) (a : AFml 0) :
    standard.Forces w closedEnv (quantified g a) ↔ ∃ n, standard.Forces w closedEnv (omegaIter a n) := by
  apply exists_congr
  intro n
  have v : standard.eval (extend closedEnv n) (numeral (coding.code a)).lift = coding.code a :=
    (standard.eval_lift ..).trans ((eval_standard ..).trans (value_numeral _))
  let ts := extend (fun _ : Fin 1 => (numeral (coding.code a)).lift) (.var 0)
  have args : (fun j => standard.eval (extend closedEnv n) (ts j)) =
      extend (fun _ : Fin 1 => Godel.formula a) n := funext (fun j => Fin.cases rfl (fun _ => v) j)
  change Truth.extension arithmetic coding w.val (g.run (fun j => standard.eval (extend closedEnv n) (ts j))) ↔ _
  rw [args,hg]
  exact transparency ..

def squareBox := quantified (iterate omegaCode)

theorem squareBox_iff (w : standard.W) (a : AFml 0) :
    standard.Forces w closedEnv (squareBox a) ↔ ∃ n, standard.Forces w closedEnv (omegaIter a n) :=
  quantified_iff _ (iterate_run omegaCode omegaCode_run) w a

private theorem iter_bot (n : Nat) : omegaIter bot n = omegaFormula n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg omegaBox ih

def squareStage := limitWorld omegaStage

theorem squareStageBounds (n : Nat) :
    standard.Forces (advance squareStage n) closedEnv ((squareBox bot).boxes (n+1)) ∧
    ¬standard.Forces (advance squareStage n) closedEnv ((squareBox bot).boxes n) := by
  have every (k : Nat) : standard.Forces (omegaStage k) closedEnv (squareBox bot) := by
    apply (squareBox_iff ..).2
    refine ⟨k+1,?_⟩
    rw [iter_bot,omegaFormula]
    exact (omegaBox_iff ..).2 ⟨1,(omegaStageBounds k 0).1⟩
  refine ⟨advanceTrue ?_ n,advanceFalse ?_ n⟩
  · exact (limitBox_iff ..).2 every
  · intro h
    obtain ⟨k,hk⟩ := (squareBox_iff ..).1 h
    rw [iter_bot] at hk
    exact (omegaStageBounds k 0).2 (standard.persistence (limitEdge omegaStage k) _ _ hk)

/- Check the order type of the initial segment used above, without an
external ordinal library. Coordinates (k,n) stand for ω·k+n. -/
open Iteration
private abbrev W := standard.W
private abbrev le (x y : W) := Subset x.val y.val
private abbrev lt (x y : W) := Earlier (next arithmetic coding) x y

private theorem chainLE {x y z : W} (h : le x y) (g : le y z) : le x z :=
  fun _ hu => g (h hu)
private theorem extendLT {x y z : W} (h : lt x y) (g : le y z) : lt x z :=
  ⟨chainLE h.1 g,fun zx => h.2 (chainLE g zx)⟩
private theorem advanceLE (x : W) {n m : Nat} (h : n ≤ m) : le (advance x n) (advance x m) := by
  induction h with
  | refl => exact fun _ => id
  | step _ ih => exact fun _ hx => Or.inl (ih hx)

def coordinate (k n : Nat) := advance (omegaStage k) n

private theorem finiteLT (k : Nat) {n m : Nat} (h : n < m) : lt (coordinate k n) (coordinate k m) := by
  refine extendLT (y := coordinate k (n+1)) ⟨fun _ => Or.inl,?_⟩ (advanceLE _ h)
  intro reverse
  have loop : standard.acc (coordinate k n) (coordinate k n) := reverse
  exact (omegaStageBounds k n).2 ((omegaStageBounds k n).1 _ loop trivial)

private theorem toLimit (xs : Nat → W) (i : Nat) : le (xs i) (limitWorld xs) :=
  fun _ h => limitEdge xs i (Or.inl h)

private theorem nextBlock (k n : Nat) : lt (coordinate k n) (omegaStage (k+1)) :=
  extendLT (finiteLT k (Nat.lt_succ_self n)) (toLimit (advance (omegaStage k)) (n+1))

private theorem blockLE {i j : Nat} (h : i ≤ j) : le (omegaStage i) (omegaStage j) := by
  induction h with
  | refl => exact fun _ => id
  | step _ ih => exact chainLE ih (nextBlock _ 0).1

private theorem monotone {i j n m : Nat} (h : i < j ∨ (i = j ∧ n < m)) :
    lt (coordinate i n) (coordinate j m) := by
  rcases h with h | ⟨rfl,h⟩
  · exact extendLT (nextBlock i n) (chainLE (blockLE h) (advanceLE _ (Nat.zero_le m)))
  · exact finiteLT _ h

theorem lexicographic (i j n m : Nat) :
    Earlier (next arithmetic coding) (coordinate i n) (coordinate j m) ↔
      i < j ∨ (i = j ∧ n < m) := by
  refine ⟨fun h => ?_,monotone⟩
  apply Classical.byContradiction
  intro bad
  by_cases e : i = j ∧ n = m
  · obtain ⟨rfl,rfl⟩ := e
    exact h.2 (fun _ => id)
  · exact h.2 (monotone (i := j) (n := m) (j := i) (m := n) (by omega)).1

private theorem belowLimit {w : W} {xs : Nat → W} (h : ¬le (limitWorld xs) w) : ∃ n, le w (xs n) := by
  apply Classical.byContradiction
  intro bad
  apply h
  rintro _ ⟨_,⟨n,rfl⟩,hx⟩
  exact successor_below _ (fun _ _ => Or.inl) (xs n).property w.property (fun hn => bad ⟨n,hn⟩) hx

private theorem bounded (w : W) (k : Nat) (h : le w (omegaStage k)) : ∃ i n, w = coordinate i n := by
  induction k with
  | zero =>
    refine ⟨0,0,Subtype.ext (antisymm h ?_)⟩
    rintro _ ⟨_,bad,_⟩
    exact bad.elim
  | succ k ih =>
    by_cases other : le (omegaStage (k+1)) w
    · exact ⟨k+1,0,Subtype.ext (antisymm h other)⟩
    obtain ⟨n,hn⟩ := belowLimit (xs := advance (omegaStage k)) other
    clear other h
    induction n with
    | zero => exact ih hn
    | succ n rec =>
      by_cases g : le w (coordinate k n)
      · exact rec g
      · exact ⟨k,n+1,Subtype.ext (antisymm hn
          (successor_below _ (fun _ _ => Or.inl) (coordinate k n).property w.property g))⟩

theorem squareInitialSegment (w : W) :
    Earlier (next arithmetic coding) w squareStage ↔ ∃ k n, w = coordinate k n := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := belowLimit (xs := omegaStage) h.2
    exact bounded w k hk
  · rintro ⟨k,n,rfl⟩
    exact extendLT (nextBlock k n) (toLimit omegaStage (k+1))

end PaperAudit.Arithmetic
