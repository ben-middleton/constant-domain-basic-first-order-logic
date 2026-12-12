import BQL.Iteration
import BQL.Deduction
import BQL.Properties

/-! The appendix's two fixed points. Locally, iterate Φ from the empty set
by successors and unions to the first fixed stage. A global stage is a set of earlier
world valuations. The first stage with an unchanged valuation is Θ.
We stop there and add a loop at Θ alone. -/
namespace BQL.Truth
open Formula Iteration

inductive Predicate : Nat → Type where
  | eq : Predicate 2
  | truth : Predicate 1

def language (F : Nat → Type) : Language := ⟨F,Predicate⟩

structure Arithmetic where
  Func : Nat → Type
  interpret : ∀ {n}, Func n → (Fin n → Nat) → Nat

abbrev Lang (A : Arithmetic) := language A.Func

variable (A : Arithmetic)

def termVal (ρ : Fin n → Nat) : Term (Lang A) n → Nat
  | .var x => ρ x
  | .app f ts => A.interpret f (fun j => termVal ρ (ts j))

structure Coding (A : Arithmetic) where
  code : Sentence (Lang A) → Nat
  injective : ∀ {a b}, code a = code b → a = b

structure Instance (A : Arithmetic) where
  {arity : Nat}
  formula : Formula (Lang A) arity
  env : Fin arity → Nat

abbrev Valuation := Instance A → Prop
abbrev Predecessors := Valuation A → Prop

def localTruth (S : Predecessors A) (X : Nat → Prop) :
    {n : Nat} → (Fin n → Nat) → Formula (Lang A) n → Prop
  | _, _, .top => True
  | _, _, .bot => False
  | _, ρ, .atom .eq ts => termVal A ρ (ts 0) = termVal A ρ (ts 1)
  | _, ρ, .atom .truth ts => X (termVal A ρ (ts 0))
  | _, ρ, .conj a b => localTruth S X ρ a ∧ localTruth S X ρ b
  | _, ρ, .disj a b => localTruth S X ρ a ∨ localTruth S X ρ b
  | _, ρ, .imp a b => ∀ v, S v → v ⟨a,ρ⟩ → v ⟨b,ρ⟩
  | _, ρ, .all a => ∀ d, localTruth S X (extend ρ d) a
  | _, ρ, .ex a => ∃ d, localTruth S X (extend ρ d) a

theorem localMono {S T : Predecessors A} {X Y : Nat → Prop}
    (ts : Subset T S) (xy : Subset X Y) (ρ : Fin n → Nat) (a : Formula (Lang A) n) :
    localTruth A S X ρ a → localTruth A T Y ρ a := by
  induction a with
  | top | bot => exact id
  | atom r => cases r with | eq => exact id | truth => exact fun h => xy h
  | conj _ _ ih ik => exact fun h => ⟨ih ρ h.1,ik ρ h.2⟩
  | disj _ _ ih ik => exact Or.imp (ih ρ) (ik ρ)
  | imp => exact fun h v hv => h v (ts hv)
  | all _ ih => exact fun h d => ih _ (h d)
  | ex _ ih => exact fun ⟨d,h⟩ => ⟨d,ih _ h⟩

variable (C : Coding A)

def operator (S : Predecessors A) (X : Nat → Prop) : Nat → Prop := fun n =>
  ∃ a, C.code a = n ∧ localTruth A S X closedEnv a

/-- The local iteration starts at the empty union, applies Φ at successors
and takes unions at limits. Its union is itself a generated stage. -/
def extension (S : Predecessors A) : Nat → Prop := total (operator A C S)

theorem operatorMono {S T : Predecessors A} {X Y : Nat → Prop} (ts : Subset T S) (xy : Subset X Y) :
    Subset (operator A C S X) (operator A C T Y) :=
  fun _ ⟨a,e,h⟩ => ⟨a,e,localMono A ts xy _ a h⟩

/-- Lemma 18. Every generated approximation is contained in its successor. -/
theorem operatorIncreasing (S : Predecessors A) {X} (h : Stage (operator A C S) X) :
    Subset X (operator A C S X) := by
  induction h with
  | step _ ih => exact operatorMono A C (fun _ => id) ih
  | limit U _ ih =>
    rintro i ⟨x,hx,hi⟩
    exact operatorMono A C (fun _ => id) (fun _ h => ⟨x,hx,h⟩) (ih x hx hi)

theorem leastExtension (S : Predecessors A) {X} (pre : Subset (operator A C S X) X) :
    Subset (extension A C S) X := by
  have below {Y} (h : Stage (operator A C S) Y) : Subset Y X := by
    induction h with
    | step _ ih => exact fun _ hy => pre (operatorMono A C (fun _ => id) ih hy)
    | limit _ _ ih => exact fun _ ⟨_,hx,hy⟩ => ih _ hx hy
  exact fun _ ⟨_,h,hi⟩ => below h hi

theorem closure (S : Predecessors A) : operator A C S (extension A C S) = extension A C S :=
  antisymm (contained _ (.step (stage_total _))) (operatorIncreasing A C S (stage_total _))

/-- Lemmas 19–20. The extension is the unique generated stage at which
applying Φ leaves the approximation unchanged. -/
theorem localStable (S : Predecessors A) :
    Stage (operator A C S) (extension A C S) ∧ ∀ X, Stage (operator A C S) X →
      (operator A C S X = X ↔ X = extension A C S) := by
  refine ⟨stage_total _,fun X hx => ⟨fun h => ?_,fun e => e.symm ▸ closure A C S⟩⟩
  exact antisymm (contained _ hx) (leastExtension A C S (fun _ hi => h ▸ hi))

theorem decreasing {S T : Predecessors A} (st : Subset S T) :
    Subset (extension A C T) (extension A C S) :=
  leastExtension A C T (fun _ h => (closure A C S) ▸ operatorMono A C st (fun _ => id) h)

def point (S : Predecessors A) : Valuation A :=
  fun i => localTruth A S (extension A C S) i.env i.formula

/-- The unrestricted successor in the descending chain of the appendix.
The new stage sees all previous valuations and the current one. -/
def adjoin (S : Predecessors A) : Predecessors A := fun v => S v ∨ v = point A C S

/-- The test in footnote 13 compares the whole valuation S(α) with S(α+1),
before putting a loop on either world. -/
def StableAt (S : Predecessors A) := point A C S = point A C (adjoin A C S)

/-- Generate just the initial segment through Θ. No successor world is added
once the unrestricted successor would have the same valuation. -/
def next (S : Predecessors A) : Predecessors A :=
  fun v => S v ∨ (v = point A C S ∧ ¬ StableAt A C S)

abbrev World := {S // Stage (next A C) S}
def root : World A C := ⟨total (next A C),stage_total _⟩

private theorem inc (S) : Subset S (next A C S) := fun _ => Or.inl
private theorem grow (S) : Subset S (adjoin A C S) := fun _ => Or.inl

theorem next_of_stable {S} (h : StableAt A C S) : next A C S = S :=
  antisymm (fun _ hv => hv.elim id (fun k => (k.2 h).elim)) (inc A C S)

theorem next_of_change {S} (h : ¬ StableAt A C S) : next A C S = adjoin A C S :=
  antisymm (fun _ => Or.imp_right And.left) (fun _ => Or.imp_right (fun e => ⟨e,h⟩))

theorem point_antitone {S T} (h : Subset S T) : Subset (point A C T) (point A C S) :=
  fun i => localMono A h (decreasing A C h) i.env i.formula

/-- Every member was contributed by a stage at which the valuation changed. -/
private theorem contributed {S : Predecessors A} (hs : Stage (next A C) S) {v} (hv : S v) :
    ∃ u : World A C, Subset (next A C u.val) S ∧ point A C u.val = v ∧ ¬ StableAt A C u.val := by
  induction hs with
  | step hu ih =>
    rcases hv with h | ⟨rfl,change⟩
    · obtain ⟨u,us,rfl,d⟩ := ih h
      exact ⟨u,fun _ h => Or.inl (us h),rfl,d⟩
    · exact ⟨⟨_,hu⟩,fun _ => id,rfl,change⟩
  | limit s _ ih =>
    obtain ⟨t,ht,hv⟩ := hv
    obtain ⟨u,ut,rfl,d⟩ := ih t ht hv
    exact ⟨u,fun _ h => ⟨t,ht,ut h⟩,rfl,d⟩

theorem origin {S : Predecessors A} (hs : Stage (next A C) S) {v} (hv : S v) :
    ∃ u : World A C, Subset u.val S ∧ point A C u.val = v := by
  obtain ⟨u,h,e,_⟩ := contributed A C hs hv
  exact ⟨u,fun _ hx => h (Or.inl hx),e⟩

/-- Even at Θ the set of earlier valuations omits the world's own valuation. -/
theorem point_not_mem (w : World A C) : ¬w.val (point A C w.val) := by
  intro h
  obtain ⟨u,us,eq,change⟩ := contributed A C w.property h
  rw [next_of_change A C change] at us
  exact change (antisymm (fun _ hv => point_antitone A C us (eq ▸ hv))
    (point_antitone A C (grow A C u.val)))

theorem root_stable : StableAt A C (root A C).val := by
  apply Classical.byContradiction
  intro h
  have hx : next A C (root A C).val (point A C (root A C).val) := Or.inr ⟨rfl,h⟩
  exact point_not_mem A C (root A C) (contained _ (.step (root A C).property) hx)

theorem stable_iff_root (w : World A C) : StableAt A C w.val ↔ w = root A C :=
  ⟨fun h => Subtype.ext (fixedStage _ (inc A C) w.property (next_of_stable A C h)),
    fun e => e ▸ root_stable A C⟩

theorem unchanged_iff_root (w : World A C) :
    point A C w.val = point A C (next A C w.val) ↔ w = root A C := by
  rw [← stable_iff_root]
  by_cases h : StableAt A C w.val
  · rw [next_of_stable A C h]
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [next_of_change A C h]
    rfl

/-- Every retained stage occurs in the unrestricted iteration. -/
theorem unrestrictedStage (w : World A C) : Stage (adjoin A C) w.val := by
  obtain ⟨s,hs⟩ := w
  change Stage (adjoin A C) s
  induction hs with
  | @step s _ ih =>
    by_cases h : StableAt A C s
    · rwa [next_of_stable A C h]
    · rw [next_of_change A C h]
      exact .step ih
  | limit S _ ih => exact .limit S ih

/-- Lemma 22 concerns all later stages of the unrestricted chain. -/
def GloballyStable (S : Predecessors A) := ∀ T, Stage (adjoin A C) T →
  Subset S T → point A C T = point A C S

private theorem last_of_stable {S} (hs : Stage (adjoin A C) S) (h : StableAt A C S) :
    adjoin A C S = total (adjoin A C) := by
  apply fixedStage _ (grow A C) (.step hs)
  exact antisymm (fun _ hx => hx.elim id (fun e => Or.inr (e.trans (Eq.symm h)))) (grow A C _)

theorem globallyStable_iff {S} (hs : Stage (adjoin A C) S) :
    GloballyStable A C S ↔ StableAt A C S := by
  refine ⟨fun h => (h _ (.step hs) (grow A C S)).symm, fun h T ht st => ?_⟩
  by_cases ts : Subset T S
  · rw [antisymm ts st]
  · have eq : T = adjoin A C S := antisymm
      (by rw [last_of_stable A C hs h]; exact contained _ ht)
      (successor_below _ (grow A C) hs ht ts)
    rw [eq]
    exact Eq.symm h

/-- Θ is the *least* stage after which all formula/assignment pairs have
constant truth values. The comparison uses the untruncated iteration. -/
theorem firstStable : Stage (adjoin A C) (root A C).val ∧ GloballyStable A C (root A C).val ∧
    ∀ S, Stage (adjoin A C) S → GloballyStable A C S → Subset (root A C).val S := by
  have hr := unrestrictedStage A C (root A C)
  refine ⟨hr,(globallyStable_iff A C hr).2 (root_stable A C),fun S hs h => ?_⟩
  apply Classical.byContradiction
  intro bad
  have sub := successor_below _ (grow A C) hs hr bad
  rw [last_of_stable A C hs ((globallyStable_iff A C hs).1 h)] at sub
  exact point_not_mem A C (root A C) (sub (contained _ (.step hr) (Or.inr rfl)))

/-- The worlds retained in the model are exactly the unrestricted stages
through Θ, with no gaps at successors or limits. -/
theorem through_root (S : Predecessors A) :
    Stage (next A C) S ↔ Stage (adjoin A C) S ∧ Subset S (root A C).val := by
  refine ⟨fun h => ⟨unrestrictedStage A C ⟨S,h⟩,contained _ h⟩,?_⟩
  rintro ⟨h,le⟩
  induction h with
  | @step s hs ih =>
    have sub : Subset s (root A C).val := fun _ hx => le (Or.inl hx)
    have change : ¬StableAt A C s := by
      intro stable
      have eq := antisymm sub ((firstStable A C).2.2 s hs ((globallyStable_iff A C hs).2 stable))
      exact point_not_mem A C (root A C) (le (Or.inr (congrArg (point A C) eq.symm)))
    rw [← next_of_change A C change]
    exact .step (ih sub)
  | limit U _ ih =>
    exact .limit U (fun s hs => ih s hs (fun _ hx => le ⟨s,hs,hx⟩))

/-- The successor of u is contained in w exactly when u is strictly earlier
than w, or both are Θ. See `access_iff`. -/
def model : Model (Lang A) where
  W := World A C
  D := Nat
  worlds := ⟨root A C⟩
  domain := ⟨0⟩
  acc w u := Subset (next A C u.val) w.val
  trans h k := fun _ hx => h (Or.inl (k hx))
  func := A.interpret
  rel := fun {k} r w ts => match k, r, ts with
    | _, .eq, ts => ts 0 = ts 1
    | _, .truth, ts => extension A C w.val (ts 0)
  persist := by
    intro k r w u ts e
    cases r with
    | eq => exact id
    | truth => exact fun h => decreasing A C (fun _ hx => e (Or.inl hx)) h

theorem root_loop : (model A C).acc (root A C) (root A C) :=
  contained _ (.step (root A C).property)

theorem reflexive_iff_root (w : World A C) : (model A C).acc w w ↔ w = root A C :=
  ⟨fun h => Subtype.ext (fixedStage _ (inc A C) w.property (antisymm h (inc A C _))),
    fun eq => eq ▸ root_loop A C⟩

theorem access_iff (w u : World A C) :
    (model A C).acc w u ↔ Earlier (next A C) u w ∨ (w = root A C ∧ u = root A C) := by
  constructor
  · intro h
    have uw : Subset u.val w.val := fun _ hx => h (Or.inl hx)
    by_cases wu : Subset w.val u.val
    · have e : w = u := Subtype.ext (antisymm wu uw)
      have r := (reflexive_iff_root A C u).1 (e ▸ h)
      exact Or.inr ⟨e.trans r,r⟩
    · exact Or.inl ⟨uw,wu⟩
  · rintro (h | ⟨rfl,rfl⟩)
    · exact successor_below _ (inc A C) u.property w.property h.2
    · exact root_loop A C

theorem predecessors (w : World A C) (v : Valuation A) :
    w.val v ↔ ∃ u : World A C, Earlier (next A C) u w ∧ point A C u.val = v := by
  constructor
  · intro h
    obtain ⟨u,hu,e,d⟩ := contributed A C w.property h
    exact ⟨u,((access_iff A C w u).1 hu).resolve_right
      (fun r => d ((stable_iff_root A C u).2 r.2)),e⟩
  · rintro ⟨u,h,rfl⟩
    have d : ¬StableAt A C u.val := fun st => h.2
      ((stable_iff_root A C u).1 st ▸ contained _ w.property)
    exact successor_below _ (inc A C) u.property w.property h.2 (Or.inr ⟨rfl,d⟩)

/-- No two distinct worlds in the final model have the same valuation. -/
theorem point_injective {u w : World A C} (e : point A C u.val = point A C w.val) : u = w := by
  have sub {x y : World A C} (eq : point A C x.val = point A C y.val) : Subset x.val y.val := by
    apply Classical.byContradiction
    intro bad
    have yx := (comparable _ (inc A C) x.property y.property).resolve_right bad
    exact point_not_mem A C x ((predecessors A C x _).2 ⟨y,⟨yx,bad⟩,eq.symm⟩)
  exact Subtype.ext (antisymm (sub e) (sub e.symm))

theorem linearStages (u v : World A C) : u = v ∨ (model A C).acc u v ∨ (model A C).acc v u := by
  by_cases uv : Subset u.val v.val
  · by_cases vu : Subset v.val u.val
    · exact Or.inl (Subtype.ext (antisymm uv vu))
    · exact Or.inr (Or.inr (successor_below _ (inc A C) u.property v.property vu))
  · exact Or.inr (Or.inl (successor_below _ (inc A C) v.property u.property uv))

/-- Restrict the edges of the model without changing the interpretations. -/
private def restrictEdges (R : World A C → World A C → Prop)
    (tr : ∀ {w u z}, R w u → R u z → R w z)
    (sub : ∀ {w u}, R w u → (model A C).acc w u) : Model (Lang A) :=
  { model A C with
    acc := R
    trans := tr
    persist := fun h => (model A C).persist (sub h) }

/-- The model Mᵀ at Θ, with the strict descent relation of the appendix. -/
def strictModel : Model (Lang A) :=
  restrictEdges A C (fun w u => Earlier (next A C) u w)
    (fun h k => ⟨fun _ hx => h.1 (k.1 hx),fun e => h.2 (fun _ hx => k.1 (e hx))⟩)
    (fun e => (access_iff ..).2 (Or.inl e))

section
variable (R : World A C → World A C → Prop)
  (tr : ∀ {w u z}, R w u → R u z → R w z)
  (sub : ∀ {w u}, R w u → (model A C).acc w u)

private theorem eval_restrict (t : Term (Lang A) n) (ρ : Fin n → Nat) :
    (restrictEdges A C R tr sub).eval ρ t = termVal A ρ t := by
  induction t with
  | var => rfl
  | app f _ ih => exact congrArg (A.interpret f) (funext ih)

/-- Both before and after the loop is added, forcing agrees with the
valuation computed from the local iteration. Only implication sees the loop. -/
private theorem truth_restrict (earlier : ∀ {w u}, Earlier (next A C) u w → R w u)
    (a : Formula (Lang A) n) (w : World A C) (ρ : Fin n → Nat) :
    (restrictEdges A C R tr sub).Forces w ρ a ↔ point A C w.val ⟨a,ρ⟩ := by
  induction a generalizing w with
  | top | bot => rfl
  | atom r ts =>
    cases r with
    | eq => change (_ = _) ↔ (_ = _); simp only [eval_restrict]
    | truth => change extension A C _ _ ↔ extension A C _ _; simp only [eval_restrict]
  | conj _ _ ih ik => exact and_congr (ih ..) (ik ..)
  | disj _ _ ih ik => exact or_congr (ih ..) (ik ..)
  | all _ ih => exact forall_congr' (fun _ => ih ..)
  | ex _ ih => exact exists_congr (fun _ => ih ..)
  | imp a b ih ik =>
    constructor
    · intro h v hv ha
      obtain ⟨u,lt,rfl⟩ := (predecessors A C w v).1 hv
      exact (ik u ρ).1 (h u (earlier lt) ((ih u ρ).2 ha))
    · intro h u e ha
      apply (ik u ρ).2
      have hA := (ih u ρ).1 ha
      rcases (access_iff A C w u).1 (sub e) with lt | ⟨rfl,rfl⟩
      · exact h _ ((predecessors A C w _).2 ⟨u,lt,rfl⟩) hA
      · -- The new loop tests the implication at Θ itself. Its value
        -- agrees with that at the unrestricted successor Θ+1.
        change point A C (root A C).val ⟨imp a b,ρ⟩ at h
        rw [show point A C (root A C).val = _ from root_stable A C] at h
        exact h _ (Or.inr rfl) hA
end

theorem eval_standard (t : Term (Lang A) n) (ρ : Fin n → Nat) :
    (model A C).eval ρ t = termVal A ρ t :=
  eval_restrict A C (model A C).acc (model A C).trans (fun h => h) t ρ

theorem truthBefore (a : Formula (Lang A) n) (w : World A C) (ρ : Fin n → Nat) :
    (strictModel A C).Forces w ρ a ↔ point A C w.val ⟨a,ρ⟩ :=
  truth_restrict A C (strictModel A C).acc (strictModel A C).trans
    (fun e => (access_iff ..).2 (Or.inl e)) (fun h => h) a w ρ

theorem truth (a : Formula (Lang A) n) (w : World A C) (ρ : Fin n → Nat) :
    (model A C).Forces w ρ a ↔ point A C w.val ⟨a,ρ⟩ :=
  truth_restrict A C (model A C).acc (model A C).trans (fun h => h)
    (fun e => (access_iff ..).2 (Or.inl e)) a w ρ

/-- Lemma 23. Adding the loop at Θ preserves forcing at every stage. -/
theorem loopPreserves (w : World A C) (ρ : Fin n → Nat) (a : Formula (Lang A) n) :
    (strictModel A C).Forces w ρ a ↔ (model A C).Forces w ρ a :=
  (truthBefore A C a w ρ).trans (truth A C a w ρ).symm

/-- Lemma 20 in the irreflexive model Mᵀ at Θ. -/
theorem transparencyBefore (w : World A C) (a : Sentence (Lang A)) :
    extension A C w.val (C.code a) ↔ (strictModel A C).Forces w closedEnv a := by
  rw [truthBefore, ← closure A C w.val]
  constructor
  · rintro ⟨b,e,h⟩
    exact C.injective e ▸ h
  · exact fun h => ⟨a,rfl,h⟩

theorem transparency (w : World A C) (a : Sentence (Lang A)) :
    extension A C w.val (C.code a) ↔ (model A C).Forces w closedEnv a :=
  (transparencyBefore A C w a).trans (loopPreserves A C w closedEnv a)

end BQL.Truth
