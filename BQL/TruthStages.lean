import BQL.NaiveTruth

namespace BQL.Truth
open Formula Iteration

def initial : standard.W :=
  ⟨sup (fun _ => False),.limit _ (fun _ h => h.elim)⟩

def successorWorld (w : standard.W) : standard.W := ⟨next arithmetic coding w.val,.step w.property⟩

theorem successorEdge (w : standard.W) : standard.acc (successorWorld w) w :=
  fun _ => id

theorem successorRoot : successorWorld standardRoot = standardRoot :=
  Subtype.ext (next_of_stable arithmetic coding (root_stable ..))

theorem initialTerminal (u : standard.W) : ¬standard.acc initial u := by
  have h : standard.Forces initial closedEnv (imp top bot) := by
    apply (truth ..).2
    rintro _ ⟨_,hf,_⟩
    exact hf.elim
  exact fun e => h u e trivial

theorem rootSees (u : standard.W) : standard.acc standardRoot u :=
  contained _ (.step u.property)

/-- A box at the successor tests precisely what held at the preceding
world. At Θ the successor operation stays put and the loop does this test. -/
theorem successorBox_iff (w : standard.W) (ρ : Fin n → Nat) (a : AFml n) :
    standard.Forces (successorWorld w) ρ a.box ↔ standard.Forces w ρ a := by
  refine ⟨fun h => h w (successorEdge w) trivial,fun h => ?_⟩
  apply (truth ..).2
  rintro v (old | ⟨rfl,_⟩) _
  · obtain ⟨u,lt,rfl⟩ := (predecessors arithmetic coding w v).1 old
    exact (truth ..).1 (standard.persistence ((access_iff ..).2 (Or.inl lt)) ρ a h)
  · exact (truth ..).1 h

def finiteWorld : Nat → standard.W
  | 0 => initial
  | n+1 => successorWorld (finiteWorld n)

theorem finiteBoxes (n : Nat) : standard.Forces (finiteWorld n) closedEnv ((bot : AFml 0).boxes (n+1)) := by
  induction n with
  | zero => exact fun u e => (initialTerminal u e).elim
  | succ n ih => exact (successorBox_iff ..).2 ih

theorem finiteStrict (n : Nat) : ¬standard.Forces (finiteWorld n) closedEnv ((bot : AFml 0).boxes n) := by
  induction n with
  | zero => exact id
  | succ n ih => exact fun h => ih (h _ (successorEdge _) trivial)

theorem rootBeyondFinite (n : Nat) : standardRoot ≠ finiteWorld n := by
  intro eq
  have h := finiteBoxes n
  rw [← eq] at h
  have impossible (k : Nat) : ¬standard.Forces standardRoot closedEnv ((bot : AFml 0).boxes k) := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (h _ (root_loop ..) trivial)
  exact impossible _ h

theorem classicalDoubleNegationFails :
    ¬standard.Forces standardRoot closedEnv (imp (imp (equal zeroTerm zeroTerm) bot) bot) := fun h =>
  h initial (rootSees _) (fun u e => (initialTerminal u e).elim)

/-- The usual uncurried induction principle already fails for the predicate y = 0. -/
theorem uncurriedInductionFails :
    let a : AFml 1 := equal (.var 0) zeroTerm
    let step := a.subst (extend (fun i => .var i.succ) (successor (.var 0)))
    ¬standard.Forces standardRoot closedEnv (imp (conj (a.inst zeroTerm) (all (imp a step))) (all a)) := by
  intro a step h
  have hall := h initial (rootSees _) ⟨rfl,fun _ u e => (initialTerminal u e).elim⟩
  exact Nat.noConfusion (show 1 = 0 from hall (1 : Nat))

end BQL.Truth
