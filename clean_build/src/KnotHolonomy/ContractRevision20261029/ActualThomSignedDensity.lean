import KnotHolonomy.ContractRevision20261029.ActualReferenceCurvatureOffAngularSupport
import KnotHolonomy.ContractRevision20261027.NativeActualNormalEulerThomStage05Bundle
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincarePairingBundle
import KnotHolonomy.ContractRevision20261029.ActualAmbientReducedCurvatureTrace
import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw
open KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients
namespace KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity

variable {K : Representative} {d : ImmersedDisk K}
section MetricRatio
variable (G : Geometry d) (g : Metric G)

/-- The arbitrary-basis native signed density specializes to the original
volumeCoefficient in its original tangent frame. -/
theorem nativeHodgeBasisVolume_original (q : Complement G) :
    nativeHodgeBasisVolume G g q (actualTangentBasis q) = volumeCoefficient G g q := by
  rw [nativeHodgeBasisVolume_eq_signedDensity]
  have hg : (actualMetricBilinear g q).toMatrix (actualTangentBasis q) =
      ASDGeometry.metricGram G g q := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hg]
  rfl

/-- Any genuine actual basis gives exactly the SAME original signed
four-form density. No orientation-preserving chart assumption is inserted. -/
theorem nativeFourFormRatio_any_basis (q : Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 4]→L[ℝ] ℝ)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) :
    A (tangentFrame G q) / volumeCoefficient G g q =
      A b / (nativeScalarOrientationSign (orientationForm G q b) *
        Real.sqrt ((actualMetricBilinear g q).toMatrix b).det) := by
  have h (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) :
      A e / nativeHodgeBasisVolume G g q e =
        A (actualMetricBasis g q) / nativeOrientationSign G q := by
    rw [nativeHodgeBasisVolume, div_div_eq_mul_div,
      ← nativeTopForm_basis_change A e (actualMetricBasis g q)]
  rw [← nativeHodgeBasisVolume_eq_signedDensity]
  have ht : (actualTangentBasis q : Fin 4 → TangentSpace (𝓡 4) q) = tangentFrame G q := rfl
  have hp := h (actualTangentBasis q)
  rw [nativeHodgeBasisVolume_original, ht] at hp
  exact hp.trans (h b).symm
end MetricRatio
end KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity
end
