import BQL

/-! Statement checks against arXiv 2001.00936v4.
The separate Calculi and Stabilization checks examine C1–C5 and Θ. -/
namespace PaperAudit.Statements
open BQL Formula Canonical

variable {L : Language} {Γ Δ : Theory L 0} {a b c : Sentence L}

-- Theorems 1 and 2
theorem theorem1 (M : Model L) (w u : M.W) (ρ : Fin n → M.D) (x : Formula L n) :
    M.Forces w ρ x → M.acc w u → M.Forces u ρ x := fun h e => M.persistence e ρ x h

theorem theorem2 (h : Entails Γ a) : ∃ xs : List (Sentence L), (∀ x ∈ xs, Γ x) ∧
    Entails (fun x => x ∈ xs) a := compactness h

-- Lemmas 1 and 2 are sequents. Detachment is unavailable in Basic.
theorem distribution : Basic (single (conj a (disj b c))) (disj (conj a b) (conj a c)) :=
  Derivation.distributeOr (.global rfl)

theorem infiniteDistribution (x : Formula L 1) :
    Basic (single (conj a (ex x))) (ex (conj a.lift x)) :=
  Derivation.distributeEx (.global rfl)

-- Lemmas 3–6. The paper's level −1 is some 0. Its level n is some (n+1).
theorem lemma3 : Basic (single (imp (conj a b) c)) (imp a (imp b c)) := Derivation.release (.global rfl)
theorem lemma4 (x : Formula L 1) (n : Nat) : Basic (single (all (x.boxes n))) ((all x).boxes n) :=
  Derivation.allEmbedding n (.global rfl)
theorem lemma5 (p : Basic Γ a) (n : Nat) : Basic (boxed Γ n) (a.boxes n) := regularity p n
theorem lemma6 (xs : List (Sentence L)) (n : Nat)
    (p : Derivation L (some (n+1)) Γ (fun x => x ∈ xs) a) :
    Basic Γ ((imp (conjunction xs) a).boxes n) := relativeDeduction xs p

-- Theorems 3 and 4
theorem theorem3 (p : Proves Γ a) : ∃ n, Basic Γ (a.boxes n) := reduction p
theorem theorem4 (p : Proves Γ (disj a b)) (l : Proves (insert a Γ) c) (r : Proves (insert b Γ) c) :
    Proves Γ c := unrestrictedOr p l r

/-- Theorem 5 with distinct premise sets. The eigenconstant may occur in Γ. -/
theorem existential (x : Formula L 1) (i : L.Func 0)
    (fx : Symbol.fn i ∉ x.symbols) (fb : Symbol.fn i ∉ b.symbols)
    (fresh : ∀ y, Δ y → Symbol.fn i ∉ y.symbols)
    (left : Proves Γ (ex x)) (right : Proves (insert (x.inst (constTerm i)) Δ) b) :
    Proves (fun y => Γ y ∨ Δ y) b :=
  unrestrictedExNamed i fx fb fresh left right

-- Lemmas 7 and 8 work even without the external existential rule.
theorem lemma7 (e : Bool) : TJK L e (single (imp (conj a b) c)) (imp a (imp b c)) :=
  TJK.release (.hyp rfl)
theorem lemma8 (e : Bool) (xs : List (Sentence L)) (p : Basic (fun x => x ∈ xs) a) :
    TJK L e empty (imp (conjunction xs) a) := internalization xs p

-- In particular the singleton conclusions have no trailing ⊤.
theorem lemma6Singleton (n : Nat) (p : Derivation L (some (n+1)) Γ (single b) a) :
    Basic Γ ((imp b a).boxes n) :=
  lemma6 [b] n (p.weaken (fun _ => id) (fun _ e => List.mem_singleton.mpr e.symm))

theorem lemma8Singleton (e : Bool) (p : Basic (single b) a) : TJK L e empty (imp b a) :=
  lemma8 e [b] (p.weaken (fun _ eq => List.mem_singleton.mpr eq.symm) (fun _ => id))

-- Theorem 6, Proposition 1, Lemma 9 and Corollary 1
theorem theorem6 : Proves Γ a ↔ TJK L true Γ a := equivalentTJK
theorem proposition1 : TJK L false Γ a ↔ TJK L true Γ a := redundantExistentialElim.symm
theorem lemma9 (p : Derivation L none Γ Δ a) :
    ∀ (M : Model L) w u ρ, M.acc w w → M.acc w u →
      M.Satisfies w ρ Γ → M.Satisfies u ρ Δ → M.Forces u ρ a := generalizedSoundness p
theorem corollary1 (p : Proves Γ a) : Entails Γ a := soundness p

-- Proposition 2 and Lemmas 10–12
def proposition2 (t : Term L 0) : Model L := Canonical.model (pointNonempty t) ⟨t⟩

section Countable
variable (enum : Nat → Sentence L) (covers : ∀ x, ∃ n, enum n = x)
include covers

theorem relativeExtension (w : Point L) (h : ¬ Basic w.mem (imp a b)) :
    ∃ u, Access w u ∧ u.mem a ∧ ¬ u.mem b :=
  Canonical.relativeExtension w enum covers (fun mem => h (.global mem))

theorem truthLemma (t : Term L 0) (w : Point L) :
    (Canonical.model (pointNonempty t) ⟨t⟩).Forces w Term.var a ↔ w.mem a := by
  simpa only [subst_var] using Canonical.truthLemma enum covers (pointNonempty t) ⟨t⟩ w Term.var a

theorem extension (fresh : FreshFor Γ) (h : ¬ Proves Γ a) :
    ∃ w : Point L, Incl Γ w.mem ∧ ¬ w.mem a ∧ (∀ b, Proves w.mem b → w.mem b) := by
  obtain ⟨w,r,g,n⟩ := primeExtension fresh enum covers h
  exact ⟨w,g,n,fun _ => w.rootClosure r⟩
end Countable

-- Theorem 7 subsumes Lemma 13, including formulas already in L⁺.
theorem theorem7 {G : Theory (parameters L) 0} {x} (h : Entails G x) : Proves G x :=
  completeWithConstant (L := parameters L) ⟨Sum.inr 0⟩ h
theorem adequateBase : Derivable Γ a ↔ Entails Γ a := adequate

-- Lemma 14. The common world need not be reflexive.
theorem lemma14 (M : Model L) {I : Type} [Nonempty I] (w : M.W) (u : I → M.W)
    (atoms : ∀ {n} (r : L.Rel n) ts, M.rel r w ts ↔ ∀ i, M.rel r (u i) ts)
    (loops : ∀ i, M.acc (u i) (u i)) (edges : ∀ i, M.acc w (u i))
    (cover : ∀ z, M.acc w z → z ≠ w → ∃ i, M.acc (u i) z)
    {x : Formula L n} (hx : NegativeFragment x) (ρ : Fin n → M.D) :
    M.Forces w ρ x ↔ ∀ i, M.Forces (u i) ρ x :=
  intersection M w u atoms loops edges cover hx ρ

-- Theorems 8 and 9 subsume Lemmas 15 and 16. The witness belongs to L.
theorem theorem8 (f : ∀ x, Γ x → NegativeFragment x) (h : Entails Γ (disj a b)) :
    Entails Γ a ∨ Entails Γ b := disjunctionProperty Γ f a b h
theorem theorem9 (f : ∀ x, Γ x → NegativeFragment x) (hc : Nonempty (L.Func 0))
    (x : Formula L 1) (h : Entails Γ (ex x)) : ∃ t : Term L 0, Entails Γ (x.inst t) := by
  obtain ⟨i⟩ := hc
  exact existenceProperty Γ f (constTerm i) x h

-- Theorem 10 over the whole proof language, even for constant-free L.
theorem theorem10 (x : Sentence (parameters L)) : Basic empty x ↔ Proves empty x :=
  sameTheorems (L := parameters L) ⟨Sum.inr 0⟩ x

section Equality
open Identity
variable (E : L.Rel 2)

/-- §7. Separate the two semantic clauses so neither hides extra conditions. -/
theorem congruence :
    ND ((inclusion L).rel E) false (image (inclusion L) Γ) ((inclusion L).form a) ↔
      ∀ M : Model L, (∀ w, Congruent E M w) →
        ∀ w ρ, M.acc w w → M.Satisfies w ρ Γ → M.Forces w ρ a :=
  adequateCongruence Γ a

theorem diagonal :
    ND ((inclusion L).rel E) true (image (inclusion L) Γ) ((inclusion L).form a) ↔
      ∀ M : Model L, Diagonal E M →
        ∀ w ρ, M.acc w w → M.Satisfies w ρ Γ → M.Forces w ρ a :=
  adequateDiagonal Γ a

theorem rules_iff_laws (d : Bool) :
    ND ((inclusion L).rel E) d (image (inclusion L) Γ) ((inclusion L).form a) ↔ Proof E d Γ a :=
  (adequateRules ..).trans (adequateEquality ..).symm

abbrev WithIdentity (E : L.Rel 2) (d : Bool) (Γ : Theory L 0) (a : Sentence L) :=
  ND ((inclusion L).rel E) d (image (inclusion L) Γ) ((inclusion L).form a)

theorem congruenceDP (hf : ∀ a, Γ a → NegativeFragment a)
    (p : WithIdentity E false Γ (disj a b)) :
    WithIdentity E false Γ a ∨ WithIdentity E false Γ b :=
  (congruenceDisjunction hf ((rules_iff_laws E false).mp p)).imp
    (rules_iff_laws E false).mpr (rules_iff_laws E false).mpr

theorem congruenceEP (hf : ∀ a, Γ a → NegativeFragment a) (t : Term L 0)
    (x : Formula L 1) (p : WithIdentity E false Γ (ex x)) :
    ∃ r, WithIdentity E false Γ (x.inst r) :=
  (congruenceExistence hf t ((rules_iff_laws E false).mp p)).imp (fun _ => (rules_iff_laws E false).mpr)

-- The one-directional predicate condition in Congruent is an equivalence.
theorem congruentRelations (M : Model L) (w) (h : Congruent E M w) (r : L.Rel n)
    (x y : Fin n → M.D) (e : ∀ i, EqAt E M w (x i) (y i)) : M.rel r w x ↔ M.rel r w y :=
  h.rel_iff r x y e

end Equality

section Appendix
open Truth Iteration
variable (S : Predecessors arithmetic)

-- Lemmas 17 and 18. On generated stages, the inflationary presentation
-- computes exactly the paper's successor operation Φ.
theorem lemma17 {X Y} (h : Subset X Y) :
    Subset (operator arithmetic coding S X) (operator arithmetic coding S Y) :=
  operatorMono _ _ (fun _ => id) h

theorem lemma18 {X} (h : Stage (operator arithmetic coding S) X) :
    Subset X (operator arithmetic coding S X) ∧
    localStep arithmetic coding S X = operator arithmetic coding S X :=
  ⟨operatorIncreasing _ _ S h, localSuccessor _ _ S ((localStages ..).2 h)⟩

theorem localOrder : WellFounded (Earlier (operator arithmetic coding S)) ∧
    ∀ X Y, Stage (operator arithmetic coding S) X → Stage (operator arithmetic coding S) Y →
      Subset X Y ∨ Subset Y X :=
  ⟨localWellFounded ..,fun _ _ => localComparable arithmetic coding S⟩

-- Lemmas 19–20. The first fixed stage is the semantic extension.
theorem localStable :
    Stage (operator arithmetic coding S) (Truth.extension arithmetic coding S) ∧
    ∀ X, Stage (operator arithmetic coding S) X →
      (operator arithmetic coding S X = X ↔ X = Truth.extension arithmetic coding S) :=
  Truth.localStable arithmetic coding S

theorem lemma20 (w : standard.W) (x : AFml 0) :
    (strictModel arithmetic coding).Forces w closedEnv x ↔
      Truth.extension arithmetic coding w.val (coding.code x) :=
  (transparencyBefore arithmetic coding w x).symm

-- Lemma 21. The global iteration is ordered by inclusion of predecessor sets.
theorem lemma21 (u w : standard.W) (h : Subset u.val w.val) :
    Subset (Truth.extension arithmetic coding w.val) (Truth.extension arithmetic coding u.val) :=
  decreasing _ _ h

-- Lemma 22 is checked in Stabilization.lean. Check the size and order claims here.
theorem wellOrdered : WellFounded (Earlier (next arithmetic coding)) :=
  Iteration.wellFounded _ (fun _ _ => Or.inl)
theorem countableStagesCheck : ∃ f : standard.W → Nat, ∀ u v, f u = f v → u = v := countableStages
theorem boxBounds (k n : Nat) :
    standard.Forces (advance (omegaStage k) n) closedEnv ((omegaFormula k).boxes (n+1)) ∧
    ¬ standard.Forces (advance (omegaStage k) (n+1)) closedEnv ((omegaFormula k).boxes (n+1)) :=
  ⟨(omegaStageBounds k n).1, (omegaStageBounds k (n+1)).2⟩

-- Lemma 23 with standard arithmetic and *all* sentence instances of TB.
theorem lemma23 : standard.acc standardRoot standardRoot ∧ standard.Satisfies standardRoot closedEnv NT :=
  standardAtTheta.2.2.2
theorem identityCheck (w : standard.W) (t s : ATerm n) (ρ : Fin n → Nat) :
    standard.Forces w ρ (equal t s) ↔ termVal arithmetic ρ t = termVal arithmetic ρ s :=
  forces_equal w ρ t s
theorem truthCheck (w : standard.W) (x : AFml 0) :
    standard.Forces w closedEnv (truthOf (numeral (Godel.formula x))) ↔ standard.Forces w closedEnv x := by
  change Truth.extension _ _ w.val (standard.eval closedEnv _) ↔ _
  rw [eval_standard,value_numeral]
  exact transparency arithmetic coding w x
theorem tarskiCheck (x : AFml 0) : NT (iffF (truthOf (numeral (Godel.formula x))) x) := .ax _ (.tarski x)
theorem inductionCheck (x : AFml (n+1)) : NT (Truth.close (inductionAxiom x)) := .ax _ (.inductionRule x)

-- Arithmetic already has a constant. Proving directly or with L⁺ gives
-- the same sentence consequences, with arbitrary additional premises.
theorem arithmeticParameters (G : Theory ArithmeticLanguage 0) (x : AFml 0) :
    Derivable G x ↔ Proves G x :=
  derivable_iff_proves ⟨PR.zero⟩

/-- Theorem 11 with the base-language proof convention of Theorem 7. -/
theorem omegaConsistency (x : AFml 1) :
    ((∀ n, Derivable NT (x.inst (numeral n))) → ¬ Derivable (insert (all x) NT) bot) ∧
    (Derivable NT (ex x) → ∃ n, ¬ Derivable (insert (x.inst (numeral n)) NT) bot) :=
  Truth.omegaConsistency x

theorem theorem11 (x : AFml 1) :
    ((∀ n, TJK ArithmeticLanguage true NT (x.inst (numeral n))) →
      ¬ TJK ArithmeticLanguage true (insert (all x) NT) bot) ∧
    (TJK ArithmeticLanguage true NT (ex x) →
      ∃ n, ¬ TJK ArithmeticLanguage true (insert (x.inst (numeral n)) NT) bot) :=
  tjkOmegaConsistency x

-- Corollary 2 and both subsequent claims
theorem corollary2 : ¬ Derivable NT bot := fun p => nonTriviality ((arithmeticParameters ..).1 p)
theorem omegaRule : ¬ OmegaClosure bot := omegaRuleNontrivial
theorem strongOmega (x : AFml 1) (h : ∀ n, Proves NT (x.inst (numeral n))) :
    ¬ Proves NT (ex (imp x bot)) := omegaConsistencyStrong x h

end Appendix
end PaperAudit.Statements
