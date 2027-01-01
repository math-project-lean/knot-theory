import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Separability of the SAME native spatial Hilbert space. The original
cone measure is finite for its original positive cone parameter, and
its original manifold is second countable. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261029.NativeConeHilbertSeparable
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis FixedCone SU2OneForm

theorem nativeConeHilbert_separable (K : Representative) {nu : ℝ} (hnu : 0 < nu) :
    TopologicalSpace.SeparableSpace (H K nu) := by
  letI := patchedConeMeasure_isFinite K hnu
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

#print axioms nativeConeHilbert_separable
end KnotHolonomy.ContractRevision20261029.NativeConeHilbertSeparable
end
