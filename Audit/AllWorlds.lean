import BQL

/-! Basic logic in §3, footnote 7 and the proof of Theorem 10. -/
namespace PaperAudit.AllWorlds
open BQL Formula Canonical

variable {L : Language} {Γ : Theory L 0} {a : Sentence L}

def Consequence (Γ : Theory L 0) (a : Sentence L) :=
  ∀ (M : Model L) w ρ, M.Satisfies w ρ Γ → M.Forces w ρ a

theorem adequateBasic (hc : Nonempty (L.Func 0)) : Basic Γ a ↔ Consequence Γ a :=
  BQL.adequateBasic hc

theorem basicBase :
    Basic (image (inclusion L) Γ) ((inclusion L).form a) ↔ Consequence Γ a :=
  basic_iff_entails

theorem compact (h : Consequence Γ a) : ∃ xs : List (Sentence L),
    (∀ b ∈ xs, Γ b) ∧ Consequence (fun b => b ∈ xs) a :=
  compactnessEverywhere h

/-- The base language can lack constants even when an existential is provable. -/
theorem noConstantsNeeded (L : Language) : BasicDerivable (L := L) empty (ex top) :=
  basic_iff_entails.mpr (fun M _ _ _ => ⟨Classical.choice M.domain,trivial⟩)

private def terminal (L : Language) : Model L where
  W := Unit
  D := Unit
  worlds := ⟨()⟩
  domain := ⟨()⟩
  acc _ _ := False
  trans := False.elim
  func _ _ := ()
  rel _ _ _ := False
  persist := fun e => e.elim

/-- Theorem 10 holds for theorems and cannot be extended to arbitrary premises. -/
theorem proper (L : Language) :
    let p : Sentence L := conj top (imp top bot)
    Derivable (single p) bot ∧ ¬BasicDerivable (single p) bot := by
  intro p
  refine ⟨adequate.mpr (modusPonensAtRoot top bot),fun h => ?_⟩
  apply basic_iff_entails.mp h (terminal L) () Fin.elim0
  rintro _ rfl
  exact ⟨trivial,fun _ e => e.elim⟩

end PaperAudit.AllWorlds
