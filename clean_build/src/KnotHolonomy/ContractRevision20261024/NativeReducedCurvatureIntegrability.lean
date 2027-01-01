import KnotHolonomy.ContractRevision20261024.NativeReducedCurvatureFrame
import KnotHolonomy.ContractRevision20261024.NativeCurvatureRealForm

/-!
Actual integrability of the unchanged original reduced curvature density.
Its raw pointwise frame is replaced by the proved smooth source frame
using the original area ratio law, not by assuming the raw chart choice
continuous. The SAME compact source and properSourceAreaMeasure are used.
The only contract assumption is C.Conditions; no IntegerOutput or
integrability conclusion is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeReducedCurvatureIntegrability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open NativeProperSourceFrame NativeReducedCurvatureFrame NativeCurvatureRealForm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

theorem nativeReducedDensity_eq_frame (hC : C.Conditions) (p : PuncturedSource d) :
    ASDCharacteristicNumbers.reducedC1Density S.bundle C.reducedLine C.lineReference p =
      -(nativeReducedFrameScalar S C p).im / (2 * Real.pi) := by
  have h := normalizedBilinear_sourceBasis d p (nativeReducedSourceTensor S C hC p)
    (nativeReducedSourceTensor_self S C hC p)
  simpa only [nativeReducedSourceTensor_apply, ASDCharacteristicNumbers.reducedC1Density,
    nativeReducedFrameScalar] using h

theorem nativeReducedDensity_continuous (hC : C.Conditions) :
    Continuous (ASDCharacteristicNumbers.reducedC1Density S.bundle C.reducedLine
      C.lineReference) := by
  have he : ASDCharacteristicNumbers.reducedC1Density S.bundle C.reducedLine
      C.lineReference = fun p => -(nativeReducedFrameScalar S C p).im / (2 * Real.pi) :=
    funext (nativeReducedDensity_eq_frame S C hC)
  rw [he]
  exact (Complex.continuous_im.comp
    (nativeReducedFrameScalar_smooth S C hC).continuous).neg.div_const (2 * Real.pi)

theorem nativeReducedReference_LIntegrable (hC : C.Conditions) :
    ASDCharacteristicNumbers.LIntegrable S.bundle C.reducedLine C.lineReference :=
  properSource_continuous_integrable d (nativeReducedDensity_continuous S C hC)

end KnotHolonomy.ContractRevision20261024.NativeReducedCurvatureIntegrability
