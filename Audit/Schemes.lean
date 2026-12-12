import BQL

/-! The axiom table on pp. 4–5, restricted to sentences as required by C1.
Count the left and right alternatives of a rule separately. -/
namespace PaperAudit.Calculi
open BQL Formula
variable {L : Language}

inductive Listed (level : Level) : Sentence L → Prop where
  | identity : Listed level (imp a a)
  | toTop : Listed level (imp a top)
  | fromBot : Listed level (imp bot a)
  | meet : Listed level (imp (conj (imp c a) (imp c b)) (imp c (conj a b)))
  | projectL : Listed level (imp (conj a b) a)
  | projectR : Listed level (imp (conj a b) b)
  | injectL : Listed level (imp a (disj a b))
  | injectR : Listed level (imp b (disj a b))
  | join : Listed level (imp (conj (imp a c) (imp b c)) (imp (disj a b) c))
  | dist : Listed level (imp (conj a (disj b c)) (disj (conj a b) (conj a c)))
  | intoAll : Listed level (imp (all (imp a.lift b)) (imp a (all b)))
  | allInst (t) : Listed level (imp (all a) (a.inst t))
  | exInst (t) : Listed level (imp (a.inst t) (ex a))
  | fromEx : Listed level (imp (all (imp a b.lift)) (imp (ex a) b))
  | cd : Listed level (imp (all (disj a.lift b)) (disj a (all b)))
  | infDist : Listed level (imp (conj a (ex b)) (ex (conj a.lift b)))
  | trans : level = .dj ∨ level = .tj ∨ level = .tjk →
      Listed level (imp (conj (imp a b) (imp b c)) (imp a c))
  | suffixing : level = .tj ∨ level = .tjk →
      Listed level (imp (imp a b) (imp (imp b c) (imp a c)))
  | prefixing : level = .tj ∨ level = .tjk →
      Listed level (imp (imp a b) (imp (imp c a) (imp c b)))
  | weakening : level = .tjk → Listed level (imp a (imp b a))

variable {l : Level} {x : Sentence L}

private theorem table : Listed l x ↔ ∃ ax : Axiom x, ax.Enabled l := by
  constructor
  · intro h
    cases h with
    | identity => exact ⟨.id,trivial⟩
    | toTop => exact ⟨.top,trivial⟩
    | fromBot => exact ⟨.bot,trivial⟩
    | meet => exact ⟨.meet,trivial⟩
    | projectL => exact ⟨.left,trivial⟩
    | projectR => exact ⟨.right,trivial⟩
    | injectL => exact ⟨.inl,trivial⟩
    | injectR => exact ⟨.inr,trivial⟩
    | join => exact ⟨.join,trivial⟩
    | dist => exact ⟨.dist,trivial⟩
    | intoAll => exact ⟨.iAll,trivial⟩
    | allInst t => exact ⟨.allE t,trivial⟩
    | exInst t => exact ⟨.exI t,trivial⟩
    | fromEx => exact ⟨.iEx,trivial⟩
    | cd => exact ⟨.cd,trivial⟩
    | infDist => exact ⟨.iDist,trivial⟩
    | trans ok => exact ⟨.trans,by cases l <;> simp_all [Axiom.Enabled]⟩
    | prefixing ok => exact ⟨.prefixing,ok⟩
    | suffixing ok => exact ⟨.suffixing,ok⟩
    | weakening ok => exact ⟨.weakening,ok⟩
  · rintro ⟨ax,ok⟩
    cases ax with
    | id => exact .identity
    | top => exact .toTop
    | bot => exact .fromBot
    | meet => exact .meet
    | left => exact .projectL
    | right => exact .projectR
    | inl => exact .injectL
    | inr => exact .injectR
    | join => exact .join
    | dist => exact .dist
    | iAll => exact .intoAll
    | allE t => exact .allInst t
    | exI t => exact .exInst t
    | iEx => exact .fromEx
    | cd => exact .cd
    | iDist => exact .infDist
    | trans => exact .trans (by cases l <;> simp_all [Axiom.Enabled])
    | prefixing => exact .prefixing ok
    | suffixing => exact .suffixing ok
    | weakening => exact .weakening ok

/-- All and only the displayed schemes, at each of the four levels. -/
theorem schemes : Listed l x ↔ Nonempty (Scheme l x) := by
  rw [table]
  cases l
  case basic | dj | tj => exact ⟨fun ⟨a,e⟩ => ⟨⟨a,e⟩⟩,fun ⟨⟨a,e⟩⟩ => ⟨a,e⟩⟩
  · exact ⟨fun ⟨a,_⟩ => ⟨a⟩,fun ⟨a⟩ => ⟨a,by cases a <;> simp [Axiom.Enabled]⟩⟩

end PaperAudit.Calculi
