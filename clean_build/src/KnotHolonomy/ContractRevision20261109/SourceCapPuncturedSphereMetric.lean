import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSphereImmersion

/-! The chart-independent positive smooth metric on the ACTUAL punctured
filled sphere collar is the literal pullback of the SAME original S metric.
The time-zero boundary stays in the original half-space model. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSphereMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapPuncturedSpherePhysical SourceCapPuncturedSphereImmersion
open SourceActualCapCollarMetric SourceActualCapMetricCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

def capPuncturedSphereTensor (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  let D := mfderiv (𝓡∂ 4) (𝓡 4) (capPuncturedSpherePhysical x d n S) y
  let g := S.metricData.metric.tensor (capPuncturedSpherePhysical x d n S y)
  exact (D.precomp ℝ).comp (g.comp D)

theorem capPuncturedSphereTensor_apply (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capPuncturedSphereTensor x d n hn S y u v =
      S.metricData.metric.tensor (capPuncturedSpherePhysical x d n S y)
        (mfderiv (𝓡∂ 4) (𝓡 4) (capPuncturedSpherePhysical x d n S) y u)
        (mfderiv (𝓡∂ 4) (𝓡 4) (capPuncturedSpherePhysical x d n S) y v) := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  rfl

theorem capPuncturedSphereTensor_symmetric (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
      capPuncturedSphereTensor x d n hn S y u v = capPuncturedSphereTensor x d n hn S y v u := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  exact S.metricData.metric.symmetric _ _ _

theorem capPuncturedSphereTensor_positive (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) y, u ≠ 0 → 0 < capPuncturedSphereTensor x d n hn S y u u := by
  letI := capFilledChartedSpace x d n hn
  intro u hu
  apply S.metricData.metric.positive
  intro hzero
  exact hu ((capPuncturedSpherePhysical_derivative_injective x d n hn S y)
    (hzero.trans (map_zero _).symm))

def capPuncturedSphereTimeVelocity (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) y → ℝ := by
  letI := capFilledChartedSpace x d n hn
  exact fun u => mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ)
    (fun z => (capPuncturedSphereProduct x d n z).2) y u

variable (hS : S.GeometryConditions)

include hS in
theorem capPuncturedSphereTensor_product (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capPuncturedSphereTensor x d n hn S y u v =
      capPuncturedSphereTimeVelocity x d n hn y u * capPuncturedSphereTimeVelocity x d n hn y v +
      patchedConeInner d.representative (n : ℝ) (capPuncturedSphereProduct x d n y).1
        (mfderiv (𝓡∂ 4) (𝓡 3) (fun z => (capPuncturedSphereProduct x d n z).1) y u)
        (mfderiv (𝓡∂ 4) (𝓡 3) (fun z => (capPuncturedSphereProduct x d n z).1) y v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  rw [capPuncturedSphereTensor_apply,capPuncturedSpherePhysical_derivative,capPuncturedSpherePhysical_derivative]
  have ht : 1 < (capPuncturedSphereProduct x d n y).2.val :=
    (by norm_num : (1 : ℝ) < 2).trans_le (capPuncturedSphereProduct_time_ge_two x d n y)
  refine (originalProduct_metric x d S hS (capPuncturedSphereProduct x d n y) ht
    (mfderiv (𝓡∂ 4) Completion.ambientEndModel (capPuncturedSphereProduct x d n) y u)
    (mfderiv (𝓡∂ 4) Completion.ambientEndModel (capPuncturedSphereProduct x d n) y v)).trans ?_
  have hd := mfderiv_prodMk
    (((capPuncturedSphereProduct_smooth x d n hn).fst y).mdifferentiableAt (by simp))
    (((capPuncturedSphereProduct_smooth x d n hn).snd y).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 4) Completion.ambientEndModel (capPuncturedSphereProduct x d n) y = _ at hd
  rw [hd]
  rfl

include hS in
theorem capPuncturedSphereTensor_quadratic_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (capPuncturedSphereOpen x d n) =>
        capPuncturedSphereTensor x d n hn S z.proj z.2 z.2) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hs := (patchedConeInner_quadratic_contMDiff d.representative (n : ℝ)).comp
    ((capPuncturedSphereProduct_smooth x d n hn).fst.contMDiff_tangentMap (m := ∞) (by simp))
  have ht := positiveTime_velocity_smooth.comp
    ((capPuncturedSphereProduct_smooth x d n hn).snd.contMDiff_tangentMap (m := ∞) (by simp))
  apply ((ht.mul ht).add hs).congr
  intro z
  exact capPuncturedSphereTensor_product x d n hn S hS z.proj z.2 z.2

#print axioms capPuncturedSphereTensor_positive
#print axioms capPuncturedSphereTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSphereMetric
