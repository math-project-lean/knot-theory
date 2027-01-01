import KnotHolonomy.ContractRevision20261109.SourceCapCommonCollarExtension

/-! The SAME original-S metric on ambient tangent spaces above the
actual common punctured collar. It is positive there and restricts to
the previously verified intrinsic collar tensor. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAmbientSphereMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapCommonCollarExtension SourceCapPuncturedSpherePhysical SourceCapPuncturedSphereMetric
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open SourceOpenMetricRestriction SourceActualCapCollarMetric SourceActualCapMetricCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

def capAmbientSphereTensor (k : Circle) (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  let D := mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S k) z
  let g := S.metricData.metric.tensor (capExtendedSpherePhysical x d n hn S k z)
  exact (D.precomp ℝ).comp (g.comp D)

theorem capAmbientSphereTensor_apply (k : Circle) (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
    capAmbientSphereTensor x d n hn S k z u v =
      S.metricData.metric.tensor (capExtendedSpherePhysical x d n hn S k z)
        (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S k) z u)
        (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S k) z v) := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  rfl

theorem capAmbientSphereTensor_symmetric (k : Circle) (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
    capAmbientSphereTensor x d n hn S k z u v = capAmbientSphereTensor x d n hn S k z v u := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  exact S.metricData.metric.symmetric _ _ _

theorem capAmbientSphereTensor_positive (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) z, u ≠ 0 → 0 < capAmbientSphereTensor x d n hn S k z u u := by
  letI := capFilledChartedSpace x d n hn
  intro u hu
  apply S.metricData.metric.positive
  intro hzero
  exact hu ((capExtendedSpherePhysical_derivative_injective x d n hn S k z hz)
    (hzero.trans (map_zero _).symm))

theorem capAmbientSphereTensor_restrict (k : Circle) (y : capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capAmbientSphereTensor x d n hn S k y.val
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : capPuncturedSphereOpen x d n → CapFilledCarrier x d n) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : capPuncturedSphereOpen x d n → CapFilledCarrier x d n) y v) =
      capPuncturedSphereTensor x d n hn S y u v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  exact open_restrict_metric (𝓡∂ 4) (𝓡 4) (capPuncturedSphereOpen x d n)
    (capExtendedSpherePhysical x d n hn S k) (capPuncturedSpherePhysical x d n S)
    (fun y => (capExtendedSpherePhysical_value x d n hn S k y).symm)
    S.metricData.metric.tensor y
    (((capExtendedSpherePhysical_smoothOn x d n hn S k y.val y.property).contMDiffAt
      ((capPuncturedSphereOpen x d n).isOpen.mem_nhds y.property)).mdifferentiableAt (by simp)) u v

theorem capExtendedSpherePhysical_derivative (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) z,
    mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S k) z u =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true)
        (capExtendedSphereProduct x d n hn k z)
        (mfderiv (𝓡∂ 4) Completion.ambientEndModel (capExtendedSphereProduct x d n hn k) z u) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u
  exact congrArg (fun L => L u) (mfderiv_comp z
    ((nativeProductEndPoint_contMDiff S.completion true _).mdifferentiableAt (by simp))
    (((capExtendedSphereProduct_smoothOn x d n hn k z hz).contMDiffAt
      ((capPuncturedSphereOpen x d n).isOpen.mem_nhds hz)).mdifferentiableAt (by simp)))

def capExtendedSphereTimeVelocity (k : Circle) (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) z → ℝ := by
  letI := capFilledChartedSpace x d n hn
  exact fun u => mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) (fun z => (capExtendedSphereProduct x d n hn k z).2) z u

variable (hS : S.GeometryConditions)

include hS in
theorem capAmbientSphereTensor_product (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
    capAmbientSphereTensor x d n hn S k z u v =
      capExtendedSphereTimeVelocity x d n hn k z u * capExtendedSphereTimeVelocity x d n hn k z v +
      patchedConeInner d.representative (n : ℝ) (capExtendedSphereProduct x d n hn k z).1
        (mfderiv (𝓡∂ 4) (𝓡 3) (fun z => (capExtendedSphereProduct x d n hn k z).1) z u)
        (mfderiv (𝓡∂ 4) (𝓡 3) (fun z => (capExtendedSphereProduct x d n hn k z).1) z v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  rw [capAmbientSphereTensor_apply,capExtendedSpherePhysical_derivative x d n hn S k z hz,
    capExtendedSpherePhysical_derivative x d n hn S k z hz]
  have ht : 1 < (capExtendedSphereProduct x d n hn k z).2.val :=
    (by norm_num : (1 : ℝ)<2).trans_le (capExtendedSphereProduct_time_ge_two x d n hn k z hz)
  refine (originalProduct_metric x d S hS (capExtendedSphereProduct x d n hn k z) ht
    (mfderiv (𝓡∂ 4) Completion.ambientEndModel (capExtendedSphereProduct x d n hn k) z u)
    (mfderiv (𝓡∂ 4) Completion.ambientEndModel (capExtendedSphereProduct x d n hn k) z v)).trans ?_
  have hf := (capExtendedSphereProduct_smoothOn x d n hn k z hz).contMDiffAt
    ((capPuncturedSphereOpen x d n).isOpen.mem_nhds hz)
  have hd := mfderiv_prodMk (hf.fst.mdifferentiableAt (by simp)) (hf.snd.mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 4) Completion.ambientEndModel (capExtendedSphereProduct x d n hn k) z = _ at hd
  rw [hd]
  rfl

#print axioms capAmbientSphereTensor_restrict
#print axioms capAmbientSphereTensor_product
end KnotHolonomy.ContractRevision20261109.SourceCapAmbientSphereMetric
