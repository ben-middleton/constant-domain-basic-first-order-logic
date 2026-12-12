import Audit.Schemes

/-! A sentence-only reading of the two rule tables on pp. 4 and 9.
The parameter predicate names the permitted eigenconstants. The assumptions
in Γ are permanent, those in Δ may later be discharged. Weakening allows
freshness to be checked just on the open assumptions of the premise. -/

namespace PaperAudit.Calculi
open BQL Formula

variable {L : Language}
abbrev Fresh (c : L.Func 0) (a : Formula L n) := Symbol.fn c ∉ a.symbols
def Avoids (c : L.Func 0) (Γ : Theory L 0) := ∀ a, Γ a → Fresh c a
def Union (Γ Δ : Theory L 0) : Theory L 0 := fun a => Γ a ∨ Δ a

inductive System where
  | restricted
  | original (withEx : Bool)

def System.major (s : System) (Δ : Theory L 0) : Theory L 0 :=
  match s with
  | .restricted => empty
  | .original _ => Δ

/-- In the existential rule only the right branch must meet C3 and C4.
Its residual contexts G and D exclude the instance even for a vacuous quantifier. -/
inductive Named (P : L.Func 0 → Prop) (s : System) :
    Depth → Theory L 0 → Theory L 0 → Sentence L → Prop where
  | hyp : Union Γ Δ a → Named P s k Γ Δ a
  | weaken : Named P s k Γ Δ a → Incl Γ G → Incl Δ D → Named P s k G D a
  | topI : Named P s k Γ Δ top
  | botE : Named P s k Γ Δ bot → Named P s k Γ Δ a
  | andI : Named P s k Γ Δ a → Named P s k Γ Δ b → Named P s k Γ Δ (conj a b)
  | andL : Named P s k Γ Δ (conj a b) → Named P s k Γ Δ a
  | andR : Named P s k Γ Δ (conj a b) → Named P s k Γ Δ b
  | orL : Named P s k Γ Δ a → Named P s k Γ Δ (disj a b)
  | orR : Named P s k Γ Δ b → Named P s k Γ Δ (disj a b)
  | orE : Named P s k Γ Δ (disj a b) → Named P s k Γ (insert a Δ) c →
      Named P s k Γ (insert b Δ) c → Named P s k Γ Δ c
  | impE : Below j k → Named P s k Γ Δ a → Named P s j Γ (s.major Δ) (imp a b) → Named P s k Γ Δ b
  | allI : P c → Fresh c a → Avoids c Γ → Avoids c Δ →
      Named P s k Γ Δ (a.inst (constTerm c)) → Named P s k Γ Δ (all a)
  | allE (t) : Named P s k Γ Δ (all a) → Named P s k Γ Δ (a.inst t)
  | exI (t) : Named P s k Γ Δ (a.inst t) → Named P s k Γ Δ (ex a)
  | exE : s ≠ .original false → P c → Fresh c a → Fresh c b → Avoids c G → Avoids c D →
      ¬Union G D (a.inst (constTerm c)) → Incl G Γ → Incl D Δ →
      Named P s k Γ Δ (ex a) → Named P s k G (insert (a.inst (constTerm c)) D) b → Named P s k Γ Δ b
  | cd : Named P s k Γ Δ (all (disj a.lift b)) → Named P s k Γ Δ (disj a (all b))
  | impI : s = .restricted → Named P s k Γ (insert a Δ) b → Named P s k Γ Δ (imp a b)
  | trans : s = .restricted → Named P s k Γ Δ (imp a b) → Named P s k Γ Δ (imp b c) → Named P s k Γ Δ (imp a c)
  | meet : s = .restricted → Named P s k Γ Δ (imp a b) → Named P s k Γ Δ (imp a c) → Named P s k Γ Δ (imp a (conj b c))
  | join : s = .restricted → Named P s k Γ Δ (imp a c) → Named P s k Γ Δ (imp b c) → Named P s k Γ Δ (imp (disj a b) c)
  | internalAll : s = .restricted → Named P s k Γ Δ (all (imp a.lift b)) → Named P s k Γ Δ (imp a (all b))
  | internalEx : s = .restricted → Named P s k Γ Δ (all (imp a b.lift)) → Named P s k Γ Δ (imp (ex a) b)
  | ax : s ≠ .restricted → Listed .tjk a → Named P s k Γ Δ a
  | rule : s ≠ .restricted → Named P s k Γ Δ (imp a b) → Named P s k Γ Δ (imp c d) →
      Named P s k Γ Δ (imp (imp b c) (imp a d))

variable {P : L.Func 0 → Prop} {s : System} {Γ Δ : Theory L 0} {a : Sentence L}

private theorem underFresh {c : L.Func 0} (h : Avoids c Γ) :
    Translation.Maps (Translation.openConst c) Γ (lifted Γ) :=
  fun b hb => ⟨b,hb,(Translation.open_independent (h b hb)).symm⟩

private theorem underWitness {c : L.Func 0} {x : Formula L 1} (h : Avoids c Γ) (f : Fresh c x) :
    Translation.Maps (Translation.openConst c) (insert (x.inst (constTerm c)) Γ) (insert x (lifted Γ)) :=
  fun _ h' => h'.elim (fun e => Or.inl (e ▸ Translation.open_instance f)) (fun hg => Or.inr (underFresh h hg))

theorem toRestricted (p : Named P .restricted k Γ Δ a) : Derivation L k Γ Δ a := by
  induction p with
  | hyp h => exact h.elim Derivation.global Derivation.hyp
  | weaken _ g d ih => exact ih.weaken g d
  | topI => exact .topI
  | botE _ h => exact .botE h
  | andI _ _ h v => exact .andI h v
  | andL _ h => exact .andL h
  | andR _ h => exact .andR h
  | orL _ h => exact .orL h
  | orR _ h => exact .orR h
  | orE _ _ _ h u v => exact .orE h u v
  | impE e _ _ h v => exact .impE e h v
  | allI _ f g d _ h =>
    apply Derivation.allI
    simpa only [Translation.open_instance f] using Translation.tree h _ (underFresh g) (underFresh d)
  | allE t _ h => exact .allE t h
  | exI t _ h => exact .exI t h
  | exE _ _ f fb g d _ inc sub _ _ h v =>
    apply Derivation.exE h
    have r := Translation.tree v _ (underFresh g) (underWitness d f)
    rw [Translation.open_independent fb] at r
    exact r.weaken (incl_lifted inc) (incl_insert (incl_lifted sub) _)
  | cd _ h => exact .cd h
  | impI _ _ h => exact .impI h
  | trans _ _ _ h v => exact .trans h v
  | meet _ _ _ h v => exact .meet h v
  | join _ _ _ h v => exact .join h v
  | internalAll _ _ h => exact .internalAll h
  | internalEx _ _ h => exact .internalEx h
  | ax ne | rule ne => exact (ne rfl).elim

private theorem branchIncl (a : Sentence L) :
    Incl (Union Γ (insert a Δ)) (insert a (Union Γ Δ)) :=
  fun _ h => h.elim (fun hg => Or.inr (Or.inl hg)) (Or.imp_right Or.inr)

private theorem avoidUnion {c : L.Func 0} (g : Avoids c Γ) (d : Avoids c Δ) : Avoids c (Union Γ Δ) :=
  fun x h => h.elim (g x) (d x)

theorem toOriginal (p : Named P (.original e) k Γ Δ a) : TJK L e (Union Γ Δ) a := by
  induction p with
  | hyp h => exact .hyp h
  | weaken _ g d ih => exact ih.weaken (fun _ => Or.imp (fun h => g h) (fun h => d h))
  | topI => exact .topI
  | botE _ h => exact .botE h
  | andI _ _ h v => exact .andI h v
  | andL _ h => exact .andL h
  | andR _ h => exact .andR h
  | orL _ h => exact .orL h
  | orR _ h => exact .orR h
  | orE _ _ _ h u v => exact .orE h (u.weaken (branchIncl _)) (v.weaken (branchIncl _))
  | impE _ _ _ h v => exact .mp h v
  | allI _ f g d _ h =>
    apply TJK.allI
    simpa only [Translation.open_instance f] using Translation.proof h _ (underFresh (avoidUnion g d))
  | allE t _ h => exact .allE t h
  | exI t _ h => exact .exI t h
  | exE en _ f fb g d _ inc sub _ _ h v =>
    apply TJK.exE (by cases e <;> simp_all) h
    have r := Translation.proof (v.weaken (branchIncl _)) _ (underWitness (avoidUnion g d) f)
    rw [Translation.open_independent fb] at r
    exact r.weaken (incl_insert (incl_lifted (fun _ => Or.imp (fun h => inc h) (fun h => sub h))) _)
  | cd _ h => exact .cd h
  | impI eq | trans eq | meet eq | join eq | internalAll eq | internalEx eq => cases eq
  | ax _ h => exact (schemes.mp h).elim (fun ax => TJK.ax ax)
  | rule _ _ _ h v => exact .rule h v

def Supply (P : L.Func 0 → Prop) := ∀ xs : List (Symbol L), ∃ c, P c ∧ Symbol.fn c ∉ xs

def Parameter (L : Language) (c : (parameters L).Func 0) : Prop := ∃ i : Nat, c = Sum.inr i

private theorem beyond (L : Language) (xs : List (Symbol (parameters L))) :
    ∃ n, ∀ i : Nat, n ≤ i → Symbol.fn (L := parameters L) (k := 0) (Sum.inr i) ∉ xs := by
  let f : Nat → Symbol (parameters L) := fun i => .fn (k := 0) (Sum.inr i)
  have inj (i j) (e : f i = f j) : i = j := by cases e; rfl
  change ∃ n, ∀ i ≥ n, f i ∉ xs
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    by_cases e : ∃ j, f j = x
    · obtain ⟨j,rfl⟩ := e
      refine ⟨max n (j+1),fun i hi hm => ?_⟩
      rcases List.mem_cons.mp hm with eq | mem
      · have bad := inj i j eq
        omega
      · exact h i (by omega) mem
    · exact ⟨n,fun i hi hm => e ⟨i,(List.mem_cons.mp hm).resolve_right (h i hi)⟩⟩

theorem supply (L : Language) : Supply (Parameter L) := by
  intro xs
  obtain ⟨n,h⟩ := beyond L xs
  exact ⟨Sum.inr n,⟨n,rfl⟩,h n (Nat.le_refl _)⟩

private def Supported (Γ : Theory L 0) := ∃ xs : List (Symbol L),
  ∀ c : L.Func 0, Symbol.fn c ∉ xs → Avoids c Γ

private theorem noNames : Supported (L := L) empty := ⟨[], fun _ _ _ h => h.elim⟩
private theorem moreNames (d : Supported Δ) (x : Sentence L) : Supported (insert x Δ) := by
  obtain ⟨xs,h⟩ := d
  refine ⟨xs ++ x.symbols,fun c hc z hz => ?_⟩
  simp only [List.mem_append,not_or] at hc
  exact hz.elim (fun e => e ▸ hc.2) (h c hc.1 z)

private theorem finiteNames (xs : List (Sentence L)) : Supported (fun b => b ∈ xs) := by
  induction xs with
  | nil => simp [Supported,Avoids]
  | cons x xs ih => simpa only [List.mem_cons,BQL.insert] using moreNames ih x

private theorem chooseFresh (p : Supply P) (g : Supported Γ) (d : Supported Δ) (x : Formula L 1) (b : Sentence L) :
    ∃ c, P c ∧ Fresh c x ∧ Fresh c b ∧ Avoids c Γ ∧ Avoids c Δ := by
  obtain ⟨gx,hg⟩ := g
  obtain ⟨dx,hd⟩ := d
  obtain ⟨c,hc,free⟩ := p (gx ++ dx ++ x.symbols ++ b.symbols)
  simp only [List.mem_append,not_or] at free
  exact ⟨c,hc,free.1.2,free.2,hg c free.1.1.1,hd c free.1.1.2⟩

private theorem generalizeAt (p : Supply P) (g : Supported Γ) (d : Supported Δ) {x : Formula L 1}
    (q : ∀ c, Named P s k Γ Δ (x.inst (constTerm c))) : Named P s k Γ Δ (all x) := by
  obtain ⟨c,hc,f,_,hg,hd⟩ := chooseFresh p g d x top
  exact .allI hc f hg hd (q c)

/-- If the instance already occurs in the context, the right branch alone
gives the conclusion. Otherwise use the strict discharge rule. -/
private theorem eliminateAt (p : Supply P) (g : Supported Γ) (d : Supported Δ)
    {x : Formula L 1} (en : s ≠ .original false) (h : Named P s k Γ Δ (ex x))
    (q : ∀ c D, Supported D → Incl Δ D → Union Γ D (x.inst (constTerm c)) →
      Named P s k Γ D a) : Named P s k Γ Δ a := by
  obtain ⟨c,hc,f,fa,hg,hd⟩ := chooseFresh p g d x a
  by_cases mem : Union Γ Δ (x.inst (constTerm c))
  · exact q c Δ d (fun _ => id) mem
  · exact .exE en hc f fa hg hd mem (fun _ => id) (fun _ => id) h
      (q c _ (moreNames d _) (fun _ => Or.inr) (Or.inr (Or.inl rfl)))

private theorem liftedSubst (b : Formula L n) (σ : Fin n → Term L 0) (t) :
    b.lift.subst (extend σ t) = b.subst σ := by rw [lift,subst_comp]; rfl

private theorem enlarge {D : Theory L 0} (inc : Incl Δ D) : Incl (Union Γ Δ) (Union Γ D) :=
  fun _ => Or.imp_right (fun h => inc h)

private theorem mapBranch {σ : Fin n → Term L 0} {Ξ : Theory L n} {D : Theory L 0} {b : Formula L n}
    (h : Derivation.MapInto σ Ξ (Union Γ Δ)) (inc : Incl Δ D) (hb : Union Γ D (b.subst σ)) :
    Derivation.MapInto σ (insert b Ξ) (Union Γ D) :=
  fun _ h' => h'.elim (fun e => e ▸ hb) (fun hx => enlarge inc (h hx))

private theorem mapLift {σ : Fin n → Term L 0} {Ξ : Theory L n} (h : Derivation.MapInto σ Ξ Γ)
    (t : Term L 0) : Derivation.MapInto (extend σ t) (lifted Ξ) Γ := by
  rintro _ ⟨x,hx,rfl⟩
  rw [liftedSubst]
  exact h hx

private theorem nameRestricted (p : Supply P) {G D : Theory L n} {b : Formula L n}
    (h : Derivation L k G D b) (σ : Fin n → Term L 0) (g : Supported Γ) (d : Supported Δ)
    (u : Derivation.MapInto σ G Γ) (v : Derivation.MapInto σ D (Union Γ Δ)) :
    Named P .restricted k Γ Δ (b.subst σ) := by
  induction h generalizing Δ with
  | global h => exact .hyp (Or.inl (u h))
  | hyp h => exact .hyp (v h)
  | topI => exact .topI
  | botE _ h => exact .botE (h σ d u v)
  | andI _ _ h q => exact .andI (h σ d u v) (q σ d u v)
  | andL _ h => exact .andL (h σ d u v)
  | andR _ h => exact .andR (h σ d u v)
  | orL _ h => exact .orL (h σ d u v)
  | orR _ h => exact .orR (h σ d u v)
  | orE _ _ _ h l r =>
    exact .orE (h σ d u v)
      (l σ (moreNames d _) u (mapBranch v (fun _ => Or.inr) (Or.inr (Or.inl rfl))))
      (r σ (moreNames d _) u (mapBranch v (fun _ => Or.inr) (Or.inr (Or.inl rfl))))
  | impE e _ _ h q => exact .impE e (h σ d u v) (q σ noNames u (fun _ hx => hx.elim))
  | impI _ h => exact .impI rfl (h σ (moreNames d _) u (mapBranch v (fun _ => Or.inr) (Or.inr (Or.inl rfl))))
  | trans _ _ h q => exact .trans rfl (h σ d u v) (q σ d u v)
  | meet _ _ h q => exact .meet rfl (h σ d u v) (q σ d u v)
  | join _ _ h q => exact .join rfl (h σ d u v) (q σ d u v)
  | internalAll _ h => exact .internalAll rfl (by simpa only [subst,subst_lift] using h σ d u v)
  | internalEx _ h => exact .internalEx rfl (by simpa only [subst,subst_lift] using h σ d u v)
  | cd _ h => exact .cd (by simpa only [subst,subst_lift] using h σ d u v)
  | allI _ h =>
    apply generalizeAt p g d
    intro c
    rw [Canonical.inst_closed]
    exact h _ d (mapLift u _) (mapLift v _)
  | allE t _ h => rw [subst_inst]; exact .allE _ (h σ d u v)
  | exI t _ h => exact .exI _ (by simpa only [subst_inst] using h σ d u v)
  | exE _ _ h q =>
    apply eliminateAt p g d (by intro eq; cases eq) (h σ d u v)
    intro c H fin inc mem
    rw [Canonical.inst_closed] at mem
    rw [← liftedSubst _ σ (constTerm c)]
    exact q _ fin (mapLift u _) (mapBranch (mapLift v _) inc mem)
  | extra h => exact h.elim

private theorem nameOriginal (p : Supply P) {G : Theory L n} {b : Formula L n}
    (h : TJK L e G b) (σ : Fin n → Term L 0) (g : Supported Γ) (d : Supported Δ)
    (v : Derivation.MapInto σ G (Union Γ Δ)) : Named P (.original e) none Γ Δ (b.subst σ) := by
  induction h generalizing Δ with
  | hyp h => exact .hyp (v h)
  | ax h => exact .ax (by intro eq; cases eq) (schemes.mpr ⟨Axiom.substitute h σ⟩)
  | rule _ _ h q => exact .rule (by intro eq; cases eq) (h σ d v) (q σ d v)
  | topI => exact .topI
  | botE _ h => exact .botE (h σ d v)
  | andI _ _ h q => exact .andI (h σ d v) (q σ d v)
  | andL _ h => exact .andL (h σ d v)
  | andR _ h => exact .andR (h σ d v)
  | orL _ h => exact .orL (h σ d v)
  | orR _ h => exact .orR (h σ d v)
  | orE _ _ _ h l r =>
    exact .orE (h σ d v)
      (l σ (moreNames d _) (mapBranch v (fun _ => Or.inr) (Or.inr (Or.inl rfl))))
      (r σ (moreNames d _) (mapBranch v (fun _ => Or.inr) (Or.inr (Or.inl rfl))))
  | mp _ _ h q => exact .impE (j := none) trivial (h σ d v) (q σ d v)
  | cd _ h => exact .cd (by simpa only [subst,subst_lift] using h σ d v)
  | allI _ h =>
    apply generalizeAt p g d
    intro c
    rw [Canonical.inst_closed]
    exact h _ d (mapLift v _)
  | allE t _ h => rw [subst_inst]; exact .allE _ (h σ d v)
  | exI t _ h => exact .exI _ (by simpa only [subst_inst] using h σ d v)
  | exE en _ _ h q =>
    apply eliminateAt p g d (by simp [en]) (h σ d v)
    intro c H fin inc mem
    rw [Canonical.inst_closed] at mem
    rw [← liftedSubst _ σ (constTerm c)]
    exact q _ fin (mapBranch (mapLift v _) inc mem)

/-- All depths, including the basic calculus. The finite premise extraction
means the original theory may use even the entire stock of parameters. -/
theorem restricted (p : Supply P) : Named P .restricted k Γ empty a ↔ Derivation L k Γ empty a := by
  refine ⟨toRestricted, fun h => ?_⟩
  obtain ⟨xs,hx,q⟩ := FiniteSupport.finitePremises h
  apply Named.weaken _ (fun b hb => hx b hb) (fun _ => id)
  simpa only [subst_var] using nameRestricted p q Term.var (finiteNames xs) noNames
    (fun x h => x.subst_var.symm ▸ h) (fun _ h => h.elim)

/-- Both versions of TJK. -/
theorem original (p : Supply P) : Named P (.original e) none Γ empty a ↔ TJK L e Γ a := by
  refine ⟨fun h => (toOriginal h).weaken (fun _ h => h.elim id False.elim), fun h => ?_⟩
  obtain ⟨xs,hx,q⟩ := FiniteSupport.finitePremises h.toRoot
  apply Named.weaken _ (fun b hb => hx b hb) (fun _ => id)
  simpa only [subst_var] using nameOriginal p (TJK.ofRoot (e := e) q) Term.var (finiteNames xs) noNames
    (fun x h => Or.inl (x.subst_var.symm ▸ h))

/-- Theorem 6 in L⁺ using only sentences, with C1–C5 on the left. -/
theorem equivalence (L : Language) (Γ : Theory (parameters L) 0) (a : Sentence (parameters L)) :
    Named (Parameter L) .restricted none Γ empty a ↔ Named (Parameter L) (.original true) none Γ empty a :=
  (restricted (supply L)).trans (equivalentTJK.trans (original (supply L)).symm)

/-- The headline result with arbitrary base language and premise set. -/
theorem characterization (Γ : Theory L 0) (a : Sentence L) :
    Named (Parameter L) (.original true) none (image (inclusion L) Γ) empty ((inclusion L).form a) ↔
      ∀ (M : Model L) w ρ, M.acc w w → (∀ b, Γ b → M.Forces w ρ b) → M.Forces w ρ a :=
  (original (supply L)).trans (tjk_iff_entails Γ a)

/-- The restricted system and both original systems with named parameters. -/
theorem adequateNamed (s : System) (Γ : Theory L 0) (a : Sentence L) :
    Named (Parameter L) s none (image (inclusion L) Γ) empty ((inclusion L).form a) ↔ Entails Γ a := by
  cases s with
  | restricted => exact (restricted (supply L)).trans adequate
  | original e =>
    cases e with
    | false =>
      exact (original (supply L)).trans (redundantExistentialElim.symm.trans (tjk_iff_entails Γ a))
    | true => exact characterization Γ a

section Saturation
open Canonical

/-- The five defining conditions on pp. 24–26 using the sentence rules.
The flag selects basic closure or closure under the reflexive-root logic. -/
def Saturated (L : Language) (root : Bool) (G : Theory (parameters L) 0) :=
  ¬G bot ∧
  (∀ a, Named (Parameter L) .restricted (if root then none else some 0) G empty a → G a) ∧
  (∀ {a b}, G (disj a b) → G a ∨ G b) ∧
  (∀ {a}, G (ex a) → ∃ t, G (a.inst t)) ∧
  (∀ {a}, (∀ t, G (a.inst t)) → G (all a))

theorem point_iff (root : Bool) (G : Theory (parameters L) 0) :
    Saturated L root G ↔ ∃ w : Point (parameters L), w.mem = G ∧ (root = true → Access w w) := by
  constructor
  · rintro ⟨bot,cl,split,wit,tot⟩
    have derive {x} (h : Deriv (parameters L) root G empty x) : G x :=
      cl x ((restricted (supply L)).mpr h)
    let w : Point (parameters L) :=
      ⟨G,derive .topI,bot,fun h hx => derive ((h.weaken (fun _ e => e ▸ hx)
        (fun _ => id)).raise (by cases root <;> simp [Derivation.DepthLE])),fun ha hb => derive (.andI (.global ha) (.global hb)),
        split,tot,wit⟩
    refine ⟨w,rfl,fun r => ?_⟩
    intro x y i h
    apply derive
    exact .impE (j := none) (by rw [r]; exact trivial) (.global h) (.global i)
  · rintro ⟨w,rfl,loop⟩
    refine ⟨w.bot,?_,w.split,w.witness,w.total⟩
    cases root
    · exact fun _ h => w.basicClosure (toRestricted h)
    · exact fun _ h => w.rootClosure (loop rfl) (toRestricted h)

/-- Lemma 12. Infinitely many unused named parameters means the unused
indices are unbounded in ℕ. Only the proof language needs to be enumerated. -/
theorem extension {G : Theory (parameters L) 0} {x}
    (enum : Nat → Sentence (parameters L)) (covers : ∀ a, ∃ i, enum i = a)
    (unused : ∀ n, ∃ i : Nat, n ≤ i ∧ Avoids (Sum.inr i) G)
    (h : ¬Named (Parameter L) .restricted none G empty x) :
    ∃ D, Incl G D ∧ ¬D x ∧ Saturated L true D := by
  have fresh : FreshFor G := by
    intro xs
    obtain ⟨n,hn⟩ := beyond L xs
    obtain ⟨i,hi,f⟩ := unused n
    exact ⟨Sum.inr i,hn i hi,f⟩
  obtain ⟨w,r,g,b⟩ := primeExtension fresh enum covers (fun p => h ((restricted (supply L)).mpr p))
  exact ⟨w.mem,g,b,(point_iff ..).2 ⟨w,rfl,fun _ => r⟩⟩

end Saturation

end PaperAudit.Calculi
