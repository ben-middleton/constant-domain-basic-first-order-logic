# Constant Domain Basic First-Order Logic

This Lean 4 library formalizes constant domain basic first-order logic (BQL<sub>CD</sub>) and its reflexive-root variant (BQL<sub>CD</sub><sup>r</sup>). Both use transitive Kripke frames. Every world in a model shares one nonempty domain of individuals, so quantifiers range over the same objects at every world. A world forces an implication A → B when every accessible world that forces A also forces B. [Kripke semantics](BQL/Semantics.lean)

The two logics differ in where they test consequence. Basic logic tests it at every world. The reflexive-root variant tests it at worlds that can access themselves. At such a world, A and A → B together entail B. Its successors can still be irreflexive, which is why the natural deduction calculus restricts conditional proof. When proofs may use fresh parameters, the two calculi prove exactly the same sentences from empty premises in every base language, including languages without constants. [Natural deduction](BQL/Deduction.lean) · [Comparison theorem](BQL/Comparison.lean) · [Two-world counterexample](BQL/Examples.lean)

The library follows Ben Middleton’s [*Binary Kripke Semantics for a Strong Logic for Naive Truth* (arXiv:2001.00936v4)](https://arxiv.org/abs/2001.00936v4). Both soundness and completeness theorems cover arbitrary sets of sentence premises and base languages without constants.

| Evaluation worlds | Lean statement | Proof |
| --- | --- | --- |
| Reflexive worlds | `Derivable Γ a ↔ Entails Γ a` | [`BQL.adequate`](BQL/Parameters.lean) |
| All worlds | `BasicDerivable Γ a ↔ EntailsEverywhere Γ a` | [`BQL.basic_iff_entails`](BQL/Comparison.lean) |

## Naive truth

The naive truth theory NT has a Kripke model for the reflexive-root calculus whose domain is the standard natural numbers. Every world satisfies curried induction and the Tarski biconditional T(⌜A⌝) ↔ A for every sentence A, including sentences that contain the truth predicate T. Here ⌜A⌝ denotes the numeral for the Gödel code of A. [Theory and standard model](BQL/NaiveTruth.lean)

NT is **ω-consistent**. If NT proves every numeral instance of A(x), adding ∀x A(x) to NT preserves consistency. If NT proves ∃x A(x), at least one numeral instance of A(x) can be added consistently. NT also remains nontrivial under the **ω-rule**. Even when proofs may infer ∀x A(x) from all its numeral instances, they cannot derive ⊥. [ω-consistency and closure under the ω-rule](BQL/Consequences.lean)

## Build and inspect

The project uses Lean 4.19.0 and its bundled standard library. From this directory, run

```sh
lake --wfail build
```

For the [comparison with the paper and kernel replay](Audit/README.md), run

```sh
sh Audit/check.sh
```

Import the library to inspect the statements and their axiom dependencies.

```lean
import BQL

#check BQL.Model.Forces
#check BQL.adequate
#check BQL.basic_iff_entails
#check BQL.sameTheoremsBase
#check BQL.reduction
#check BQL.unrestrictedExNamed
#check BQL.Identity.adequateRules
#check BQL.Truth.firstStable
#check BQL.Truth.loopPreserves
#check BQL.Truth.standardAtTheta
#check BQL.Truth.omegaConsistency
#print axioms BQL.tjk_iff_entails
#print axioms BQL.Truth.omegaConsistency
```

## Formalized results

| Paper | Lean declarations and proof files |
| --- | --- |
| §3. Kripke semantics | `Model.Forces`, `Model.persistence`, `compactness` and `compactnessEverywhere`. One ultraproduct proof covers both consequence relations. [Semantics](BQL/Semantics.lean) · [Compactness](BQL/Compactness.lean) |
| §4. Restricted natural deduction | `Derivation.distributeOr` and `Derivation.distributeEx` give the sequents of Lemmas 1–2. `reduction` yields `unrestrictedOr` and `unrestrictedEx`. `unrestrictedExNamed` gives Theorem 5 with distinct premise sets and the paper’s freshness condition. [Calculus](BQL/Deduction.lean) · [Reduction](BQL/Reduction.lean) · [Relative deduction and regularity](BQL/DerivedRules.lean) · [Elimination](BQL/Elimination.lean) · [Named parameters](BQL/Support.lean) |
| §5. Soundness and completeness | `generalizedSoundness`, `Canonical.relativeExtension`, `Canonical.truthLemma`, `Canonical.primeExtension` and `completeness`. Finite support and compactness allow the canonical construction over a countable signature to establish strong completeness over an arbitrary signature. [Prime saturation](BQL/Saturation.lean) · [Canonical model](BQL/Canonical.lean) · [Extension](BQL/PrimeExtension.lean) · [Completeness](BQL/Completeness.lean) · [Parameter language](BQL/Parameters.lean) |
| §5. Disjunction and existence | `intersection`, `disjunctionProperty` and `existenceProperty`. The existence theorem returns a closed term of the **base** language. [Intersection lemma](BQL/Intersection.lean) · [Properties](BQL/Properties.lean) |
| §6. Basic and reflexive-root calculi | `adequateBasic` proves all-world soundness and completeness in a language with a constant. `sameTheorems` uses reduction and `unboxValid` to prove equivalence for empty premises. `sameTheoremsBase` applies it with fresh parameters in any base language. [Comparison](BQL/Comparison.lean) · [Counterexamples](BQL/Examples.lean) |
| §7. Identity | `Identity.adequateCongruence` treats equality as a world-dependent congruence. `Identity.adequateDiagonal` adds excluded middle for equality and interprets equality as actual identity. `Identity.diagonalDisjunctionFailure` shows why the disjunction property fails in the second case. [Rules](BQL/EqualityCalculus.lean) · [Quotient model](BQL/Quotient.lean) · [Disjunction and existence](BQL/IdentityRules.lean) |
| Appendix. Naive truth | `Truth.standardAtTheta` proves NT at the first stable stage. `Truth.omegaConsistency` gives both clauses of Theorem 11 with proofs in L⁺. `Truth.nonTriviality` and `Truth.omegaRuleNontrivial` cover Corollary 2 and closure under the ω-rule. [Arithmetic and coding](BQL/Arithmetic.lean) · [NT and its model](BQL/NaiveTruth.lean) · [Consistency results](BQL/Consequences.lean) |

## Reading the formalization

`Formula L n` has free variables in `Fin n`. Zero names the newest variable under a binder. In the two-context judgment `Derivation L k Γ Δ a`, the conditional premise of modus ponens can use only permanent assumptions from `Γ`. Rules that discharge an assumption put it in `Δ`. A quantifier premise extends the variable scope, which enforces freshness. At the level of base-language consequence, `Derivable` embeds the premises and conclusion into the language with countably many fresh constants. [Syntax](BQL/Syntax.lean) · [Deduction](BQL/Deduction.lean) · [Parameters](BQL/Parameters.lean)

Two proofs use different constructions from the exposition. The disjunction and existence proofs glue countermodels below a common reflexive root. The existence proof uses a shared domain of terms with additional names and an erasure argument to recover a base-language witness. [Gluing and witness extraction](BQL/Properties.lean)

The appendix uses two iterations. At each world, the local iteration starts at ∅, applies Φ at successors and takes unions at limits. Its first fixed stage interprets T. Globally, `Truth.firstStable` identifies Θ as the earliest stage whose valuation agrees with every later valuation in the unrestricted chain. `Truth.through_root` shows that the model contains exactly the stages through Θ. Each stage records only strictly earlier valuations. `Truth.loopPreserves` proves that adding the single loop at Θ to `Truth.strictModel` preserves forcing for every formula and assignment. [Iteration](BQL/Iteration.lean) · [Standard model construction](BQL/TruthModel.lean) · [Frame checks](Audit/Stabilization.lean)

Lean also proves that the stages form a countable well-order, verifies the box bounds at ω·k + n and ω² + n, and gives a counterexample to uncurried induction. [Stage bounds](BQL/OrdinalBounds.lean) · [Additional arithmetic checks](Audit/Arithmetic.lean) · [Counterexample](BQL/TruthStages.lean)

## Connection to relevant logic

The paper also identifies the reflexive-root calculus with TJKᵈ⁺. In Lean, `equivalentTJK` establishes equivalence of the two proof systems, and `tjk_iff_entails` gives TJKᵈ⁺ the same Kripke consequence relation. The original calculus and the Bᵈ⁺, DJᵈ⁺ and TJᵈ⁺ hierarchy from §2 are available through `Relevant`. Its existential-elimination flag gives both presentations of TJK, and `redundantExistentialElim` proves they derive the same conclusions. [Relevant calculi and equivalence](BQL/TJK.lean) · [Semantic characterization](BQL/Consequences.lean)
