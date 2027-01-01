import KnotHolonomy.ContractRevision20261109.SourceActualCapHalfProductMetric

/-! Exact metric readback for the SAME original outgoing covered tube on
an open positive-time product. Time may lie on either side of 2; the
original product law is used only where time is greater than 1. This
extends no metric by declaration and retains the true longitudinal speed.
The normal axis is not in the physical source of this theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261110.SourceNativeOutgoingProductMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapCollarMetric SourceActualCapCoveredCollar
open SourceActualCapMetricCalculus SourceActualCapNativeFullMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev OriginalCoveredProductSource := nativeTubeSourceOpen d.representative × Completion.PositiveTime
abbrev OriginalCoveredProductModel := sourceModel.prod 𝓘(ℝ,ℝ)

def originalCoveredProduct (n : ℕ) (q : OriginalCoveredProductSource x d) :
    Complement d.representative × Completion.PositiveTime :=
  (nativeTubeCoveredParam d.representative n q.1,q.2)

theorem originalCoveredProduct_smooth (n : ℕ) :
    ContMDiff OriginalCoveredProductModel Completion.ambientEndModel ∞
      (originalCoveredProduct x d n) :=
  ((nativeTubeCoveredParam_contMDiff d.representative n).comp contMDiff_fst).prodMk contMDiff_snd

def originalCoveredFullInclusion (q : OriginalCoveredProductSource x d) : NativeFullCollarSource :=
  (q.1.val,q.2.val)

theorem originalCoveredFullInclusion_smooth :
    ContMDiff OriginalCoveredProductModel CoveredCollarModel ∞
      (originalCoveredFullInclusion x d) :=
  ((contMDiff_subtype_val (U := nativeTubeSourceOpen d.representative)).comp contMDiff_fst).prodMk
    ((contMDiff_subtype_val (U := Completion.positiveTimeOpen)).comp contMDiff_snd)

theorem originalCoveredProduct_derivative (n : ℕ) (q : OriginalCoveredProductSource x d)
    (u : TangentSpace OriginalCoveredProductModel q) :
    mfderiv OriginalCoveredProductModel Completion.ambientEndModel
      (originalCoveredProduct x d n) q u =
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative n) q.1 u.1,u.2) := by
  change mfderiv OriginalCoveredProductModel Completion.ambientEndModel
    (Prod.map (nativeTubeCoveredParam d.representative n) (id : Completion.PositiveTime → Completion.PositiveTime)) q u = _
  rw [mfderiv_prodMap
    ((nativeTubeCoveredParam_contMDiff d.representative n q.1).mdifferentiableAt (by simp))
    mdifferentiableAt_id,mfderiv_id]
  rfl

theorem originalCoveredFullInclusion_derivative (q : OriginalCoveredProductSource x d)
    (u : TangentSpace OriginalCoveredProductModel q) :
    mfderiv OriginalCoveredProductModel CoveredCollarModel
      (originalCoveredFullInclusion x d) q u =
      (nativeTubeSourceDerivativeEquiv d.representative q.1 u.1,u.2) := by
  change mfderiv OriginalCoveredProductModel CoveredCollarModel
    (Prod.map (Subtype.val : nativeTubeSourceOpen d.representative → Source)
      (Subtype.val : Completion.PositiveTime → ℝ)) q u = _
  rw [mfderiv_prodMap
    ((contMDiff_subtype_val (n := ∞) q.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) q.2).mdifferentiableAt (by simp)),
    positiveTime_val_mfderiv]
  rfl

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def originalCoveredPhysical (q : OriginalCoveredProductSource x d) : ASDGeometry.Complement S.completion :=
  nativeProductEndPoint S.completion true (originalCoveredProduct x d nu q)

theorem originalCoveredPhysical_smooth :
    ContMDiff OriginalCoveredProductModel (𝓡 4) ∞ (originalCoveredPhysical x d S) :=
  (nativeProductEndPoint_contMDiff S.completion true).comp (originalCoveredProduct_smooth x d nu)

theorem originalCoveredPhysical_derivative (q : OriginalCoveredProductSource x d)
    (u : TangentSpace OriginalCoveredProductModel q) :
    mfderiv OriginalCoveredProductModel (𝓡 4) (originalCoveredPhysical x d S) q u =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true)
        (originalCoveredProduct x d nu q)
        (mfderiv OriginalCoveredProductModel Completion.ambientEndModel
          (originalCoveredProduct x d nu) q u) := by
  have h := mfderiv_comp q
    ((nativeProductEndPoint_contMDiff S.completion true _).mdifferentiableAt (by simp))
    ((originalCoveredProduct_smooth x d nu q).mdifferentiableAt (by simp))
  exact congrArg (fun L => L u) h

include hS in
theorem originalCoveredPhysical_metric (q : OriginalCoveredProductSource x d)
    (ht : 1<q.2.val) (hq : ‖q.1.val.2‖ ≤ innerRadius d.representative)
    (u v : TangentSpace OriginalCoveredProductModel q) :
    S.metricData.metric.tensor (originalCoveredPhysical x d S q)
      (mfderiv OriginalCoveredProductModel (𝓡 4) (originalCoveredPhysical x d S) q u)
      (mfderiv OriginalCoveredProductModel (𝓡 4) (originalCoveredPhysical x d S) q v) =
      nativeFullCollarTensor d.representative (originalCoveredFullInclusion x d q)
        (mfderiv OriginalCoveredProductModel CoveredCollarModel (originalCoveredFullInclusion x d) q u)
        (mfderiv OriginalCoveredProductModel CoveredCollarModel (originalCoveredFullInclusion x d) q v) := by
  rw [originalCoveredPhysical_derivative,originalCoveredPhysical_derivative]
  refine (originalProduct_metric x d S hS (originalCoveredProduct x d nu q) ht _ _).trans ?_
  rw [originalCoveredProduct_derivative,originalCoveredProduct_derivative]
  change _ + patchedConeInner d.representative (nu : ℝ)
    (nativeTubeCoveredParam d.representative nu q.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative nu) q.1 u.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative nu) q.1 v.1) = _
  rw [patchedConeInner_coveredParam d.representative hS.metric.1.ne' q.1 hq,
    originalCoveredFullInclusion_derivative,originalCoveredFullInclusion_derivative,
    nativeFullCollarTensor_apply,tubeProductConeTensor_apply,NormalCone.metric_one q.1.property.2]
  simp only [originalCoveredFullInclusion,add_assoc]

theorem nativeFullCollarTensor_depth_readback (q : NativeFullCollarSource)
    (u v : TangentSpace CoveredCollarModel q) :
    nativeFullCollarTensor d.representative q u v =
      nativeFullCollarTensor d.representative (q.1,q.2-2) u v := rfl

end KnotHolonomy.ContractRevision20261110.SourceNativeOutgoingProductMetric
