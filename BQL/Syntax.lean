import Std

/-! First-order syntax. Constants are nullary function symbols. A formula at depth `V` has free variables in `Fin V`. Index zero names the newest binder. -/
namespace BQL

structure Language where
  Func : Nat → Type
  Rel : Nat → Type

inductive Term (L : Language) (V : Nat) where
  | var (x : Fin V)
  | app {n : Nat} (f : L.Func n) (args : Fin n → Term L V)

inductive Formula (L : Language) : Nat → Type where
  | top : Formula L V
  | bot : Formula L V
  | atom {n : Nat} (r : L.Rel n) (args : Fin n → Term L V) : Formula L V
  | conj (a b : Formula L V) : Formula L V
  | disj (a b : Formula L V) : Formula L V
  | imp (a b : Formula L V) : Formula L V
  | all (a : Formula L (V+1)) : Formula L V
  | ex (a : Formula L (V+1)) : Formula L V

abbrev Sentence (L : Language) := Formula L 0
abbrev Theory (L : Language) (V : Nat) := Formula L V → Prop

variable {L : Language} {V U : Nat} {D : Type}

def extend (ρ : Fin V → D) (d : D) : Fin (V+1) → D := Fin.cases d ρ

def Term.bind (s : Fin V → Term L U) : Term L V → Term L U
  | .var x => s x
  | .app f ts => .app f (fun i => (ts i).bind s)

def Term.lift (t : Term L V) : Term L (V+1) :=
  t.bind (fun x => .var x.succ)

def up (s : Fin V → Term L U) : Fin (V+1) → Term L (U+1) :=
  extend (fun x => (s x).lift) (.var 0)

def Formula.subst : {V U : Nat} → (Fin V → Term L U) → Formula L V → Formula L U
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, s, .atom r ts => .atom r (fun i => (ts i).bind s)
  | _, _, s, .conj a b => .conj (a.subst s) (b.subst s)
  | _, _, s, .disj a b => .disj (a.subst s) (b.subst s)
  | _, _, s, .imp a b => .imp (a.subst s) (b.subst s)
  | _, _, s, .all a => .all (a.subst (up s))
  | _, _, s, .ex a => .ex (a.subst (up s))

def Formula.lift (a : Formula L V) := a.subst (fun x => .var x.succ)

def Formula.inst (a : Formula L (V+1)) (t : Term L V) :=
  a.subst (extend Term.var t)

/-- Bind all remaining variables. De Bruijn index zero is bound first
and therefore receives the innermost quantifier. -/
def Formula.quantify : {n : Nat} → Formula L n → Sentence L
  | 0,a => a
  | _+1,a => quantify (all a)

def Formula.box (a : Formula L V) := imp top a

def Formula.boxes (a : Formula L V) : Nat → Formula L V
  | 0 => a
  | n+1 => (a.boxes n).box

/-- Finite conjunction as in §4.1. Only the empty conjunction contributes ⊤. -/
def conjunction : List (Formula L n) → Formula L n
  | [] => .top
  | [a] => a
  | a::b::xs => .conj a (conjunction (b::xs))

theorem conjunction_intro {P : Formula L n → Prop} (unit : P .top)
    (pair : ∀ {x y}, P x → P y → P (.conj x y))
    {xs : List (Formula L n)} (h : ∀ x ∈ xs, P x) : P (conjunction xs) := by
  induction xs with
  | nil => exact unit
  | cons a xs ih =>
    cases xs with
    | nil => exact h _ (.head _)
    | cons b xs => exact pair (h _ (.head _)) (ih (fun _ hx => h _ (.tail _ hx)))

theorem conjunction_elim {P : Formula L n → Prop}
    (left : ∀ {x y}, P (.conj x y) → P x) (right : ∀ {x y}, P (.conj x y) → P y)
    {xs : List (Formula L n)} (h : P (conjunction xs)) {a} (ha : a ∈ xs) : P a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    cases xs with
    | nil => exact (List.mem_singleton.mp ha) ▸ h
    | cons c xs => exact (List.mem_cons.mp ha).elim (fun e => e ▸ left h) (fun hm => ih (right h) hm)

/-- The same finite conjunction convention for tuples of formulas. -/
def tupleConjunction (as : Fin k → Formula L n) := conjunction (List.ofFn as)

def insert (a : Formula L V) (Γ : Theory L V) : Theory L V :=
  fun b => b = a ∨ Γ b

def lifted (Γ : Theory L V) : Theory L (V+1) :=
  fun b => ∃ a, Γ a ∧ a.lift = b

def empty : Theory L V := fun _ => False

end BQL
