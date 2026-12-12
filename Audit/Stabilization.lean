import BQL

/-! Appendix A, pp. 33–37. Check the standard model itself against the
unrestricted iteration and compare forcing before and after adding the loop. -/
namespace PaperAudit
open BQL BQL.Truth BQL.Iteration

abbrev W := standard.W
abbrev obs (w : W) := point arithmetic coding w.val
abbrev before (u w : W) := Earlier (next arithmetic coding) u w

/-- One unrestricted step appends the current valuation, whether it has
stabilized or not. The minimality comparison must range over this chain. -/
def advanceChain (s : Predecessors arithmetic) : Predecessors arithmetic :=
  fun v => s v ∨ v = point arithmetic coding s

def Stable (s : Predecessors arithmetic) := ∀ t, Stage advanceChain t →
  Subset s t → point arithmetic coding t = point arithmetic coding s

theorem firstStable : Stage advanceChain standardRoot.val ∧ Stable standardRoot.val ∧
    ∀ s, Stage advanceChain s → Stable s → Subset standardRoot.val s :=
  Truth.firstStable arithmetic coding

theorem stable_iff {s} (hs : Stage advanceChain s) :
    Stable s ↔ point arithmetic coding s = point arithmetic coding (advanceChain s) :=
  globallyStable_iff arithmetic coding hs

theorem exactSegment (s : Predecessors arithmetic) :
    (∃ w : W, w.val = s) ↔ Stage advanceChain s ∧ Subset s standardRoot.val := by
  refine Iff.trans ?_ (through_root arithmetic coding s)
  exact ⟨fun ⟨w,e⟩ => e ▸ w.property,fun h => ⟨⟨s,h⟩,rfl⟩⟩

theorem noDuplicate (u w : W) (e : obs u = obs w) : u = w :=
  point_injective arithmetic coding e

theorem shape (w u : W) :
    standard.acc w u ↔ before u w ∨ (w = standardRoot ∧ u = standardRoot) :=
  access_iff ..

/-- Mᵀ at Θ, before adding the loop. -/
def beforeLoop : Model ArithmeticLanguage := { standard with
  acc := fun w u => before u w
  trans := fun h k => ⟨fun _ hx => h.1 (k.1 hx),fun e => h.2 (fun _ hx => k.1 (e hx))⟩
  persist := fun e => standard.persist ((shape _ _).2 (Or.inl e))
}

theorem strict_agrees : beforeLoop = strictModel arithmetic coding := rfl

/-- Lemma 23. Adding the single loop changes no formula at any assignment. -/
theorem preserves (w : W) (ρ : Fin n → Nat) (a : AFml n) :
    beforeLoop.Forces w ρ a ↔ standard.Forces w ρ a :=
  loopPreserves arithmetic coding w ρ a

theorem paperModel : Stage advanceChain standardRoot.val ∧ Stable standardRoot.val ∧
    (∀ s, Stage advanceChain s → Stable s → Subset standardRoot.val s) ∧
    standard.acc standardRoot standardRoot ∧ standard.Satisfies standardRoot closedEnv NT :=
  standardAtTheta

end PaperAudit
