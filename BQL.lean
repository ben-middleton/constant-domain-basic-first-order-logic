import BQL.DerivedRules
import BQL.Consequences
import BQL.EqualityCalculus
import BQL.Examples
import BQL.OrdinalBounds

/-! Binary Kripke Semantics for a Strong Logic for Naive Truth.
The main theorem is `BQL.tjk_iff_entails`. The appendix constructs the
standard model at Θ in `BQL.Truth.standardAtTheta` and proves ω-consistency
in `BQL.Truth.omegaConsistency` and `BQL.Truth.tjkOmegaConsistency`. -/
