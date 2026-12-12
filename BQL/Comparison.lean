import BQL.Parameters

namespace BQL
open Formula

namespace Model
variable {L : Language} (M : Model L)

/-- Adjoin a reflexive world below the entire frame. -/
def under : Model L where
  W := Option M.W
  D := M.D
  worlds := ⟨none⟩
  domain := M.domain
  acc w z := match w,z with
    | none,_ => True
    | some _,none => False
    | some u,some v => M.acc u v
  trans := by
    intro w z u
    cases w <;> cases z <;> cases u <;> first | exact fun _ _ => trivial | exact False.elim | exact fun _ => False.elim | exact M.trans
  func := M.func
  rel r w ts := match w with
    | none => False
    | some w => M.rel r w ts
  persist := by
    intro k r w z ts e h
    cases w <;> cases z <;> first | exact h.elim | exact e.elim | exact M.persist e h

theorem under_eval (t : Term L n) (ρ : Fin n → M.D) : M.under.eval ρ t = M.eval ρ t := by
  induction t with
  | var => rfl
  | app f _ ih => exact congrArg (M.func f) (funext ih)

theorem under_forces (w : M.W) (ρ : Fin n → M.D) (a : Formula L n) :
    M.under.Forces (some w) ρ a ↔ M.Forces w ρ a := by
  induction a generalizing w with
  | top | bot => rfl
  | atom => simp only [Forces,under_eval]; rfl
  | conj _ _ ih ik => exact and_congr (ih ..) (ik ..)
  | disj _ _ ih ik => exact or_congr (ih ..) (ik ..)
  | all _ ih => exact forall_congr' (fun _ => ih ..)
  | ex _ ih => exact exists_congr (fun _ => ih ..)
  | imp _ _ ih ik =>
    constructor
    · exact fun h z e ha => (ik ..).1 (h (some z) e ((ih ..).2 ha))
    · intro h z e ha
      cases z with
      | none => exact e.elim
      | some z => exact (ik ..).2 (h z e ((ih ..).1 ha))

end Model

def ValidEverywhere (a : Formula L n) := ∀ (M : Model L) w ρ, M.Forces w ρ a

theorem rootValidity {a : Formula L n} : Entails empty a ↔ ValidEverywhere a :=
  ⟨fun h M w ρ => (M.under_forces w ρ a).1
    (M.under.persistence (w := none) (u := some w) trivial ρ a (h M.under none ρ trivial (fun _ h => h.elim))),
    fun h M w ρ _ _ => h M w ρ⟩

variable {L : Language}

theorem basicSoundness {Γ : Theory L n} {a : Formula L n} (p : Basic Γ a) : EntailsEverywhere Γ a := by
  have q : Derivation L (some 0) empty Γ a :=
    p.cutBasic rfl (fun _ => Derivation.hyp) (fun _ h => h.elim)
  intro M w ρ g
  exact (M.under_forces w ρ a).1
    (generalizedSoundness q M.under none (some w) ρ trivial trivial (fun _ h => h.elim)
      (fun x hx => (M.under_forces w ρ x).2 (g x hx)))

namespace Canonical
private abbrev B (x y : Sentence L) := Basic (single x) y
private theorem given {a : Formula L n} : Derivation L k (single a) Δ a := .global rfl
private theorem cutOne {a b : Formula L n} (p : Basic (single a) b) (ha : Derivation L k Γ Δ a) :
    Derivation L k Γ Δ b := p.cutBasic rfl (fun _ e => e ▸ ha) (fun _ h => h.elim)
private theorem basicAll (fresh : Fresh L) {x y : F L} {a : Formula L 1}
    (h : ∀ t, B x (disj y (a.inst t))) : B x (disj y (all a)) := by
  obtain ⟨c,hc⟩ := fresh (x.symbols ++ y.symbols ++ a.symbols)
  simp only [List.mem_append,not_or] at hc
  apply Derivation.cd
  apply Derivation.allI
  have hh := Translation.tree (h (constTerm c)) (Translation.openConst c)
    (G := lifted (single x)) (D := lifted empty)
    (fun _ e => e ▸ ⟨x,rfl,(Translation.open_independent hc.1.1).symm⟩) (fun _ h => h.elim)
  simpa only [Translation.form,Translation.open_instance hc.2,Translation.open_independent hc.1.2] using hh

private theorem basicEx (fresh : Fresh L) {x y : F L} {a : Formula L 1}
    (h : ∀ t, B (conj x (a.inst t)) y) : B (conj x (ex a)) y := by
  obtain ⟨c,hc⟩ := fresh (x.symbols ++ y.symbols ++ a.symbols)
  simp only [List.mem_append,not_or] at hc
  apply Derivation.exE (Derivation.andR given)
  let T := Translation.openConst (n := 0) c
  have eq : T.form (conj x (a.inst (constTerm c))) = conj x.lift a := by
    simp only [T,Translation.form,Translation.open_independent hc.1.1,Translation.open_instance hc.2]
  have hh := Translation.tree (h (constTerm c)) T (G := single (conj x.lift a)) (D := empty)
    (fun _ e => e ▸ eq.symm) (fun _ h => h.elim)
  rw [show T.form y = y.lift from Translation.open_independent hc.1.2] at hh
  exact cutOne hh (.andI (.andL (.global ⟨_,rfl,rfl⟩)) Derivation.here)

def basicOrder (fresh : Fresh L) : Order L where
  le := B
  refl := given
  trans h v := cutOne v h
  top := .topI
  bot := .botE given
  left := .andL given
  right := .andR given
  meet := .andI
  inl := .orL given
  inr := .orR given
  join h v := .orE given (cutOne h Derivation.here) (cutOne v Derivation.here)
  dist := Derivation.distributeOr given
  allE t := .allE t given
  exI t := .exI t given
  allWitness := basicAll fresh
  exWitness := basicEx fresh

theorem basicSingleton {a b : F L} (H : HenkinLanguage L) (h : EntailsEverywhere (single b) a) :
    Basic (single b) a := by
  apply Classical.byContradiction
  intro bad
  let s : Pair (basicOrder H.fresh) := ⟨b,a,bad⟩
  obtain ⟨p,pb,pa⟩ := s.extend H.enum H.covers
  let w := p.toPoint (fun h => h)
  obtain ⟨i,_⟩ := H.fresh []
  let M := Canonical.model (L := L) ⟨w⟩ ⟨constTerm i⟩
  have truth (x : Sentence L) : M.Forces w Term.var x ↔ w.mem x := by
    simpa only [subst_var] using truthLemma H.enum H.covers _ _ w Term.var x
  exact pa ((truth a).1 (h M w Term.var (fun _ e => e ▸ (truth b).2 pb)))

theorem basicSingletonGeneral {a b : F L} (hc : Nonempty (L.Func 0)) (h : EntailsEverywhere (single b) a) :
    Basic (single b) a := by
  obtain ⟨K,F,B,⟨H⟩,inv⟩ := finiteRelabel L hc (b.symbols ++ a.symbols)
  have sem : EntailsEverywhere (single (F.form b)) (F.form a) :=
    fun M w ρ g => (F.forces M w ρ a).1 (h (F.reduct M) w ρ (fun _ e => e ▸ (F.forces M w ρ b).2 (g _ rfl)))
  have eb := F.invertForm B b (fun s hs => inv s (List.mem_append_left _ hs))
  have ea := F.invertForm B a (fun s hs => inv s (List.mem_append_right _ hs))
  exact ea ▸ B.tree (basicSingleton H sem) (fun _ e => e ▸ eb.symm) (fun _ h => h.elim)

theorem basicValid (H : HenkinLanguage L) {a : F L} (h : ValidEverywhere a) : Basic empty a :=
  cutOne (basicSingleton H (b := top) (fun M w ρ _ => h M w ρ)) .topI

end Canonical

/-- The all-world soundness and completeness used in §6. The proof
language has a constant, as L⁺ always does. -/
theorem adequateBasic {Γ : Theory L 0} {a : Sentence L} (hc : Nonempty (L.Func 0)) :
    Basic Γ a ↔ EntailsEverywhere Γ a := by
  refine ⟨basicSoundness,fun h => ?_⟩
  obtain ⟨xs,mem,valid⟩ := compactnessEverywhere h
  have pr : Basic Γ (conjunction xs) :=
    conjunction_intro .topI (fun p q => .andI p q) (fun _ h => .global (mem _ h))
  have sem : EntailsEverywhere (Canonical.single (conjunction xs)) a :=
    fun M w ρ g => valid M w ρ ((conjunction_forces ..).1 (g _ rfl))
  exact (Canonical.basicSingletonGeneral hc sem).cutBasic rfl (fun _ e => e ▸ pr) (fun _ h => h.elim)

/-- Basic derivability of base-language sentences with parameters in proofs. -/
def BasicDerivable (Γ : Theory L 0) (a : Sentence L) :=
  Basic (image (inclusion L) Γ) ((inclusion L).form a)

theorem basic_iff_entails {Γ : Theory L 0} {a : Sentence L} :
    BasicDerivable Γ a ↔ EntailsEverywhere Γ a := by
  let F := inclusion L
  constructor
  · intro p M
    let d := Classical.choice M.domain
    let N := M.expand d
    rw [← M.reduct_expand d]
    intro w ρ g
    exact (F.forces N w ρ a).2 (basicSoundness p N w ρ
      (fun _ ⟨b,hb,e⟩ => e ▸ (F.forces N w ρ b).1 (g b hb)))
  · intro h
    apply (adequateBasic (L := parameters L) ⟨Sum.inr 0⟩).2
    intro M w ρ g
    exact (F.forces M w ρ a).1 (h (F.reduct M) w ρ
      (fun b hb => (F.forces M w ρ b).2 (g _ ⟨b,hb,rfl⟩)))

/-- Each induction step adds one predecessor to test the next box. -/
theorem unboxValid {a : Formula L n} (k : Nat) (h : ValidEverywhere (a.boxes k)) :
    ValidEverywhere a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    intro M w ρ
    exact (M.under_forces w ρ _).1 (h M.under none ρ (some w) trivial trivial)

/-- Theorem 10. Reduce the reflexive-root proof to a boxed basic theorem,
remove the boxes semantically, then apply all-world completeness. -/
theorem sameTheorems (hc : Nonempty (L.Func 0)) (a : Sentence L) :
    Basic empty a ↔ Proves empty a := by
  refine ⟨fun h => h.raise trivial,fun p => ?_⟩
  obtain ⟨k,q⟩ := reduction p
  have v : ValidEverywhere (a.boxes k) :=
    fun M w ρ => basicSoundness q M w ρ (fun _ h => h.elim)
  exact (adequateBasic hc).2 (fun M w ρ _ => unboxValid k v M w ρ)

theorem sameTheoremsBase (a : Sentence L) : BasicDerivable empty a ↔ Derivable empty a := by
  have h : image (inclusion L) (empty : Theory L 0) = empty := by
    funext b
    simp [image,empty]
  rw [BasicDerivable,Derivable,h]
  exact sameTheorems (L := parameters L) ⟨Sum.inr 0⟩ _

end BQL
