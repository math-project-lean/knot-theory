import KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredDerivative

/-! Same original S metric, same actual cap collar, and same radius-
preserving native cover.  Its metric pullback equals the explicitly
constructed positive smooth full-axis tensor. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeMetricPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapPuncturedCollar SourceActualCapProductCoordinates
open SourceActualCapCollarMetric SourceActualCapCoveredCollar SourceActualCapNativeFullMetric
open SourceActualCapCoveredDerivative

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

include hS in
theorem capNativeCoveredMetric_pullback (p : CapCoveredCollarSource x d)
    (hp : ‖p.1.val.2‖ ≤ innerRadius d.representative)
    (u v : TangentSpace CoveredCollarModel p) :
    capMetricTensor x d S (capCoveredCollarPoint x d nu p)
      (mfderiv CoveredCollarModel (𝓡 4) (capCoveredCollarPoint x d nu) p u)
      (mfderiv CoveredCollarModel (𝓡 4) (capCoveredCollarPoint x d nu) p v)=
    nativeFullCollarTensor d.representative (capCoveredSourceInclusion x d p)
      (mfderiv CoveredCollarModel CoveredCollarModel (capCoveredSourceInclusion x d) p u)
      (mfderiv CoveredCollarModel CoveredCollarModel (capCoveredSourceInclusion x d) p v) := by
  have ht : 1<(capProductCoordinates x d (capCoveredCollarPoint x d nu p)).2.val :=
    lt_trans (by norm_num) (capProductCoordinates_time_gt_two x d _)
  have hm := originalProduct_metric x d S hS
    (capProductCoordinates x d (capCoveredCollarPoint x d nu p)) ht
    (mfderiv (𝓡 4) Completion.ambientEndModel (capProductCoordinates x d)
      (capCoveredCollarPoint x d nu p)
      (mfderiv CoveredCollarModel (𝓡 4) (capCoveredCollarPoint x d nu) p u))
    (mfderiv (𝓡 4) Completion.ambientEndModel (capProductCoordinates x d)
      (capCoveredCollarPoint x d nu p)
      (mfderiv CoveredCollarModel (𝓡 4) (capCoveredCollarPoint x d nu) p v))
  rw [capMetricTensor_apply,capProductPhysicalPoint_mfderiv,capProductPhysicalPoint_mfderiv]
  refine hm.trans ?_
  rw [capCoveredCollarPoint_coordinate_mfderiv,capCoveredCollarPoint_coordinate_mfderiv,
    capCoveredProductParameter_mfderiv,capCoveredProductParameter_mfderiv,
    capCoveredCollarPoint_product]
  change u.2*v.2+patchedConeInner d.representative (nu : ℝ)
    (nativeTubeCoveredParam d.representative nu p.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative nu) p.1 u.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative nu) p.1 v.1)=_
  rw [patchedConeInner_coveredParam d.representative hS.metric.1.ne' p.1 hp,
    capCoveredSourceInclusion_mfderiv,capCoveredSourceInclusion_mfderiv,
    nativeFullCollarTensor_apply,tubeProductConeTensor_apply,NormalCone.metric_one p.1.property.2]
  simp only [capCoveredSourceInclusion,add_assoc]

/-- The native collar metric is supplied at the axis as well, independently
of n and the normal radius; only its equality to the punctured cap tensor
uses the proved inner-tube restriction. -/
theorem capNativeFullMetric_supplied :
    (∀ q : NativeFullCollarSource, ∀ u v : TangentSpace CoveredCollarModel q,
      nativeFullCollarTensor d.representative q u v=
        nativeFullCollarTensor d.representative q v u) ∧
    (∀ q : NativeFullCollarSource, ∀ u : TangentSpace CoveredCollarModel q,
      u≠0 → 0<nativeFullCollarTensor d.representative q u u) ∧
    ContMDiff CoveredCollarModel.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle CoveredCollarModel NativeFullCollarSource =>
        nativeFullCollarTensor d.representative z.proj z.2 z.2) :=
  ⟨nativeFullCollarTensor_symmetric d.representative,
    nativeFullCollarTensor_positive d.representative,
    nativeFullCollarTensor_quadratic_smooth d.representative⟩

#print axioms capNativeCoveredMetric_pullback
#print axioms capNativeFullMetric_supplied
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeMetricPullback
