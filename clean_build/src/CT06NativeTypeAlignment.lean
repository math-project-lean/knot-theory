import CT06NativeCapHomology
import CT06OriginalRelativeCohomology

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06NativeTypeAlignment

open CT06OriginalFrontCap24 CT06RelativeCap24Cycle CT06NativeCapHomology
open CT06OriginalRelativeCochains CT06OriginalRelativeCohomology

variable (X : Type) [TopologicalSpace X] (A : Set X)

theorem native_coefficients_are_original :
    coef ℤ = (integralSingularCoefficients : ModuleCat.{0} ℤ) := rfl

theorem native_absolute_chains_are_original :
    abs ℤ (pair X A) = integralSingularChains X := rfl

theorem native_H2_is_original :
    Habs ℤ (pair X A) = integralSingularHomology 2 X := rfl

theorem native_cohomology_short_complex_is_original_dual :
    SCco ℤ (pair X A) = sourceSC X A := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06NativeTypeAlignment
