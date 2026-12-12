import Audit.Calculi
import Audit.Stabilization

/-! Check the axioms on p. 2 for syntactic equality with BQL.Truth.NT,
using the project's arithmetic programs and coding. -/
namespace PaperAudit.Theory
open BQL Formula Truth Calculi

/-- Index 0 in an open matrix denotes the first variable printed, so it
should become the outermost variable when quantifying the whole list. -/
def bind (a : AFml n) : AFml 0 := (a.subst (fun i => .var i.rev)).quantify

/-- A finite conjunction with no extra final conjunct. -/
def meet : {k : Nat} → (Fin k → AFml n) → AFml n
  | 0,_ => top
  | 1,xs => xs 0
  | _+2,xs => conj (xs 0) (meet (fun i => xs i.succ))

def functionLaw (f : PR k) : AFml (k+k) :=
  let xs : Fin k → ATerm (k+k) := fun i => .var (i.castAdd k)
  let ys : Fin k → ATerm (k+k) := fun i => .var (i.natAdd k)
  imp (meet (fun i => equal (xs i) (ys i))) (equal (.app f xs) (.app f ys))

inductive Printed : Theory ArithmeticLanguage 0 where
  | A1 : Printed (all (equal (.var 0) (.var 0)))
  | A2 : Printed (all (all (imp (equal (.var 1) (.var 0)) (equal (.var 0) (.var 1)))))
  | A3 : Printed (all (all (all (imp (conj (equal (.var 2) (.var 1)) (equal (.var 1) (.var 0)))
      (equal (.var 2) (.var 0))))))
  | Ie (f : PR k) : Printed (bind (functionLaw f))
  | A4 : Printed (all (all (imp (conj (equal (.var 1) (.var 0)) (truthOf (.var 1))) (truthOf (.var 0)))))
  | A5 : Printed (all (imp (equal (successor (.var 0)) zeroTerm) bot))
  | A6 : Printed (all (all (imp (equal (successor (.var 1)) (successor (.var 0))) (equal (.var 1) (.var 0)))))
  | De : Equation a b → Printed (bind (equal a b))
  | Ind (a : AFml (n+1)) : Printed (bind (imp
      (all (imp a (a.subst (extend (fun i => .var i.succ) (successor (.var 0))))))
      (imp (a.inst zeroTerm) (all a))))
  | TB (a : AFml 0) : Printed (iffF (truthOf (numeral (Godel.formula a))) a)

private theorem bind_eq (a : AFml n) : bind a = Truth.close a := (close_eq a).symm

private theorem meet_eq (xs : Fin k → AFml n) : meet xs = andTuple xs := by
  unfold andTuple tupleConjunction
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have h := ih (fun i => xs i.succ)
      rw [List.ofFn_succ] at h
      rw [List.ofFn_succ,List.ofFn_succ,meet,conjunction,h]

private theorem functionLaw_eq (f : PR k) : functionLaw f = functionCongruence f := by
  simp only [functionLaw,functionCongruence,meet_eq]

private theorem substEqual (x y : ATerm n) (ts : Fin n → ATerm m) :
    (equal x y).subst ts = equal (x.bind ts) (y.bind ts) :=
  congrArg (atom (L := ArithmeticLanguage) (n := 2) .eq) (Identity.map_two (Term.bind ts) x y)

private theorem substZero (σ : Fin n → ATerm m) : (zeroTerm : ATerm n).bind σ = zeroTerm :=
  const_bind _ _

/-- Both inclusions, including the actual order of the quantified variables. -/
theorem sameAxioms : Printed = NT := by
  funext x
  apply propext
  constructor
  · intro h
    cases h with
    | A1 => simpa only [close,substEqual,Term.bind,quantify] using NT.ax _ Schema.refl
    | A2 => simpa only [close,subst,substEqual,Term.bind,quantify] using NT.ax _ Schema.symm
    | A3 => simpa only [close,subst,substEqual,Term.bind,quantify] using NT.ax _ Schema.trans
    | Ie f => rw [bind_eq,functionLaw_eq]; exact .ax _ (.congr f)
    | A4 => simpa only [close,subst,substEqual,truthOf,Term.bind,quantify] using NT.ax _ Schema.truthCongr
    | A5 => simpa only [close,subst,substEqual,successor,Term.bind,substZero,quantify] using NT.ax _ Schema.succNeZero
    | A6 => simpa only [close,subst,substEqual,successor,Term.bind,quantify] using NT.ax _ Schema.succInj
    | De eq => rw [bind_eq]; exact .ax _ (.defining eq)
    | Ind a => rw [bind_eq]; exact .ax _ (.inductionRule a)
    | TB a => exact .ax _ (.tarski a)
  · rintro ⟨a,h⟩
    cases h with
    | refl => simpa only [close,substEqual,Term.bind,quantify] using Printed.A1
    | symm => simpa only [close,subst,substEqual,Term.bind,quantify] using Printed.A2
    | trans => simpa only [close,subst,substEqual,Term.bind,quantify] using Printed.A3
    | congr f => rw [← bind_eq,← functionLaw_eq]; exact .Ie f
    | truthCongr => simpa only [close,subst,substEqual,truthOf,Term.bind,quantify] using Printed.A4
    | succNeZero => simpa only [close,subst,substEqual,successor,Term.bind,substZero,quantify] using Printed.A5
    | succInj => simpa only [close,subst,substEqual,successor,Term.bind,quantify] using Printed.A6
    | defining eq => rw [← bind_eq]; exact .De eq
    | inductionRule a => rw [← bind_eq]; exact .Ind a
    | tarski a => exact .TB a

theorem sameModels (M : Model ArithmeticLanguage) w η :
    M.Satisfies w η Printed ↔ M.Satisfies w η NT := by rw [sameAxioms]

/-- Lemma 23 in the library's standard model, at Θ itself. -/
theorem standardPrinted : Iteration.Stage advanceChain standardRoot.val ∧ Stable standardRoot.val ∧
    (∀ s, Iteration.Stage advanceChain s → Stable s → Iteration.Subset standardRoot.val s) ∧
    standard.acc standardRoot standardRoot ∧ (∀ w, standard.Satisfies w closedEnv Printed) := by
  rw [sameAxioms]
  obtain ⟨stage,stable,least,loop,_⟩ := standardAtTheta
  exact ⟨stage,stable,least,loop,standardModel⟩

abbrev Derives (s : System) (Γ : Theory ArithmeticLanguage 0) (a : AFml 0) :=
  Named (Parameter ArithmeticLanguage) s none (image (inclusion _) Γ) empty ((inclusion _).form a)

private theorem consequences (s : System) (a : AFml 0) (G : Theory ArithmeticLanguage 0) :
    Derives s G a ↔ Proves G a :=
  (adequateNamed s G a).trans ⟨completeWithConstant ⟨PR.zero⟩,soundness⟩

/-- In all three calculi, with the paper's L⁺ convention. -/
theorem fromPrinted (s : System) (a : AFml 0) : Derives s Printed a ↔ Proves NT a := by
  rw [sameAxioms,consequences]

theorem withInstance (s : System) (b a : AFml 0) :
    Derives s (insert b Printed) a ↔ Proves (insert b NT) a := by
  rw [sameAxioms,consequences]

/-- Both clauses of Theorem 11, with the axiom list, proof language and
eigenconstant restrictions checked together. -/
theorem omegaConsistency (s : System) (a : AFml 1) :
    ((∀ n, Derives s Printed (a.inst (numeral n))) → ¬Derives s (insert (all a) Printed) bot) ∧
    (Derives s Printed (ex a) → ∃ n, ¬Derives s (insert (a.inst (numeral n)) Printed) bot) := by
  simp only [fromPrinted,withInstance]
  exact ⟨omegaConsistency_all a,omegaConsistency_ex a⟩

theorem nontrivial (s : System) : ¬Derives s Printed bot :=
  fun h => nonTriviality ((fromPrinted s bot).mp h)

end PaperAudit.Theory
