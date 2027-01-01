import KnotHolonomy.ContractRevision20261020.NativeNormalFullCoverOrientation
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTangentBasis

/-! The full-cover signed density is derived from the ORIGINAL ambient
orientation and the SAME smooth covering metric. Its off-axis value is
exactly the original hodgeAt volume coefficient in the actual covering
basis, and its smoothness extends through the original axis. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverSignedDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeNormalFullCoverOrientation NativeNormalCoverTangentBasis NativeNormalCoverMetricGram
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualNormalCoverSignedDensity (s : Completion.Surface d) (z : Model 4) : ℝ :=
  actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z *
    Real.sqrt (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z).det

include hS in
theorem actualNormalCoverSignedDensity_contDiffOn (s : Completion.Surface d) :
    ContDiffOn ℝ ∞ (actualNormalCoverSignedDensity S s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  have hroot : ContDiff ℝ ∞ (fun z => Real.sqrt
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z).det) :=
    (actualCoverMetricGram_det_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)).sqrt
        (fun z => (actualCoverMetricGram_det_pos nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z).ne')
  exact (actualNormalFullCoverOrientationSign_contDiffOn S.completion nu
    (S.atlas.charts s).chart).mul hroot.contDiffOn

theorem actualNormalCoverSignedDensity_ne_zero (s : Completion.Surface d) (z : Model 4) :
    actualNormalCoverSignedDensity S s z ≠ 0 := by
  apply mul_ne_zero
  · intro hzero
    have h := actualNormalFullCoverOrientationSign_sq S.completion nu (S.atlas.charts s).chart z
    rw [hzero,zero_pow (by decide)] at h
    exact zero_ne_one h
  · exact (Real.sqrt_pos.2 (actualCoverMetricGram_det_pos nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z)).ne'

theorem actualNormalCoverSignedDensity_eq_original (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    nativeHodgeBasisVolume S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) (actualAtlasCoverTangentBasis S hS s z) =
        actualNormalCoverSignedDensity S s z.val := by
  rw [nativeHodgeBasisVolume_eq_signedDensity,actualAtlasCoverTangentBasis_gram]
  have hb : (actualAtlasCoverTangentBasis S hS s z : Fin 4 →
      TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) =
      fun i => coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i) :=
    funext (actualAtlasCoverTangentBasis_apply S hS s z)
  rw [hb,← actualNormalFullCoverOrientationSign_eq_physical S.completion nu hS.metric.1
    (S.atlas.charts s).chart z]
  rfl

#print axioms actualNormalCoverSignedDensity_contDiffOn
#print axioms actualNormalCoverSignedDensity_eq_original

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverSignedDensity
