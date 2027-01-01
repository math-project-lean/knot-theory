import KnotHolonomy.ContractRevision20261020.NativeSmoothNormalCoverMetric
import KnotHolonomy.ContractRevision20261020.NativeLeviCivitaPullback
import KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm

/-! The local-isometry inputs of Levi-Civita naturality are derived from
the actual original cone metric and the literal covering differential.
The full-cover metric is the same smooth metric used in the normal
energy estimates. In particular no independent cover connection is
chosen for the tangent slots. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeSmoothNormalCoverMetric NativeLeviCivitaPullback NativeReferenceCoverEnergy
open NativeOrbifoldBaseDifferential NativeMetricPullbackTensorNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualAtlasCoverSmoothMetric (s : Completion.Surface d) : SmoothMetric (n := 4) (Model 4) :=
  actualSmoothNormalCoverMetric nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)

include hS in
theorem actualAtlasCover_mfderiv_metric (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v w : TangentSpace (𝓡 4) z.val) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (actualAtlasCoverSmoothMetric S hS s).tensor z.val v w =
      S.metricData.metric.tensor (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val)
        (mfderiv (𝓡 4) (𝓡 4) (coverBaseExtension S.bundle (S.atlas.charts s) q₀) z.val v)
        (mfderiv (𝓡 4) (𝓡 4) (coverBaseExtension S.bundle (S.atlas.charts s) q₀) z.val w) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hv := coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts s) q₀ z
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val v)
  have hw := coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts s) q₀ z
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hv hw
  rw [hv,hw,coverBaseExtension_apply]
  exact (actualAtlasCover_metric S hS s z _ _).symm

include hS in
theorem actualAtlasCover_mfderiv_isInvertible (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (mfderiv (𝓡 4) (𝓡 4) (coverBaseExtension S.bundle (S.atlas.charts s) q₀) z.val).IsInvertible := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := coverBaseExtension S.bundle (S.atlas.charts s) q₀
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
  let L : Model 4 →L[ℝ] TangentSpace (𝓡 4) (f z.val) :=
    (mfderiv (𝓡 4) (𝓡 4) f z.val).comp e.symm.toContinuousLinearMap
  have hL : Bijective L := actualMetricPullback_bijective_of_positive
    S.metricData.metric (f z.val) L.toLinearMap (by
      intro v hv
      have hne : e.symm v ≠ 0 := by
        intro hz
        apply hv
        apply e.symm.injective
        exact hz.trans (map_zero e.symm).symm
      have hp := (actualAtlasCoverSmoothMetric S hS s).positive z.val (e.symm v) hne
      rw [actualAtlasCover_mfderiv_metric S hS s q₀ z] at hp
      exact hp)
  let A : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (f z.val) :=
    (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  refine ⟨e.trans A,?_⟩
  ext v
  change L (e v) = mfderiv (𝓡 4) (𝓡 4) f z.val v
  simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

include hS in
theorem actualAtlasCover_mfderiv_isInvertible_germ (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ᶠ y in 𝓝 z.val,
      (mfderiv (𝓡 4) (𝓡 4) (coverBaseExtension S.bundle (S.atlas.charts s) q₀) y).IsInvertible := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property] with y hy
  exact actualAtlasCover_mfderiv_isInvertible S hS s q₀ ⟨y,hy⟩

include hS in
theorem actualAtlasCover_mfderiv_metric_germ (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ᶠ y in 𝓝 z.val, ∀ (v w : TangentSpace (𝓡 4) y),
      (actualAtlasCoverSmoothMetric S hS s).tensor y v w =
        S.metricData.metric.tensor (coverBaseExtension S.bundle (S.atlas.charts s) q₀ y)
          (mfderiv (𝓡 4) (𝓡 4) (coverBaseExtension S.bundle (S.atlas.charts s) q₀) y v)
          (mfderiv (𝓡 4) (𝓡 4) (coverBaseExtension S.bundle (S.atlas.charts s) q₀) y w) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property] with y hy
  exact actualAtlasCover_mfderiv_metric S hS s q₀ ⟨y,hy⟩

include hS in
theorem actualAtlasCover_leviCivita_mpullback (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let f := coverBaseExtension S.bundle (S.atlas.charts s) q₀
    ∀ (X Y : VectorField (n := 4) (M := ASDGeometry.Complement S.completion)),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
        (fun y => (⟨y,X y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) (f z.val) →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
        (fun y => (⟨y,Y y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) (f z.val) →
      mfderiv (𝓡 4) (𝓡 4) f z.val (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val) =
          leviCivitaFormula S.metricData.metric Y X (f z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f X Y hX hY
  exact nativeLeviCivita_mpullback (actualAtlasCoverSmoothMetric S hS s) S.metricData.metric f z.val
    (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q₀ z)
    (actualAtlasCover_mfderiv_isInvertible_germ S hS s q₀ z)
    (actualAtlasCover_mfderiv_metric_germ S hS s q₀ z) X Y hX hY

#print axioms actualAtlasCover_mfderiv_metric
#print axioms actualAtlasCover_mfderiv_isInvertible
#print axioms actualAtlasCover_leviCivita_mpullback

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
