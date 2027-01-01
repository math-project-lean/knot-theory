import KnotHolonomy.ContractRevision20261109.SourceCapDeckPhysicalMetric
import KnotHolonomy.ContractRevision20261109.SourceFiniteDeckMetricAverage

/-! A global smooth tensor that equals the SAME original-S collar tensor
has the exact same pullback under each actual deck iterate wherever both
points lie in that collar. Punctured naturality extends across the full
axis by density and continuity of quadratic tangent evaluations. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapGlobalMetricDeckGerm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapMatchedCollarMetric SourceCapDeckPhysicalMetric SourceCapAmbientSphereMetric
open SourceCapPuncturedDensity SourceOpenMetricEquality SourceOpenMetricSmooth
open SourceSmoothTensorPullback SourceFiniteDeckMetricAverage

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capGlobalMetric_iterate_on_collar (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (g : ∀ z : CapFilledCarrier x d n,
      TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ)
    (hgs : ∀ z u v, g z u v=g z v u)
    (hgq : ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2))
    (V : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hVU : (V : Set (CapFilledCarrier x d n)) ⊆ capMatchedCollarOpen x d n hn)
    (hgV : ∀ z∈V, g z=capMatchedCollarTensor x d n hn S k z)
    (m : ℕ) (z : CapFilledCarrier x d n) (hz : z∈V)
    (hDz : (capFilledPositiveDeck x d n)^[m] z∈V),
    smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[m]) g z=g z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g hgs hgq V hVU hgV m z hz hDz
  let D := (capFilledPositiveDeck x d n)^[m]
  have hD : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ D := capFilledPositiveDeck_iterate_smooth x d n hn m
  let Q : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
    V ⊓ ⟨D ⁻¹' (V : Set (CapFilledCarrier x d n)),V.isOpen.preimage hD.continuous⟩
  let A := smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4) D g
  have hAq := smoothTensorPullback_quadratic_smooth (𝓡∂ 4) (𝓡∂ 4) D hD g hgq
  have hQA : Continuous (openMetricQuadratic (𝓡∂ 4) Q A) :=
    (open_metric_quadratic_smooth (𝓡∂ 4) A univ hAq.contMDiffOn Q (fun _ => mem_univ _)).continuous
  have hQB : Continuous (openMetricQuadratic (𝓡∂ 4) Q g) :=
    (open_metric_quadratic_smooth (𝓡∂ 4) g univ hgq.contMDiffOn Q (fun _ => mem_univ _)).continuous
  apply open_metric_eq_of_dense (𝓡∂ 4) Q A g
    (smoothTensorPullback_symmetric (𝓡∂ 4) (𝓡∂ 4) D g hgs) hgs hQA hQB
    (range (capCoverInclusion x d n)) (capCoverInclusion_dense x d n) ?_ z ⟨hz,hDz⟩
  intro a ha hc u v
  have hP := capMatchedCollar_puncture_common x d n hn a (hVU ha.1) hc
  have hDP := (capFilledPositiveDeck_iterate_common_iff x d n m a).mpr hP
  change g (D a) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D a u) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D a v)=g a u v
  rw [hgV (D a) ha.2,hgV a ha.1,
    capMatchedCollarTensor_on_common x d n hn S hS k (D a) hDP,
    capMatchedCollarTensor_on_common x d n hn S hS k a hP]
  exact capAmbientSphereTensor_iterate x d n hn S k m a hP u v

#print axioms capGlobalMetric_iterate_on_collar
end KnotHolonomy.ContractRevision20261109.SourceCapGlobalMetricDeckGerm
