import KnotHolonomy.ContractRevision20261109.SourceActualCapHalfProductMetric

/-! Exact metric readback for the SAME original incoming covered tube on
an open positive-time product. Time may lie on either side of 2; the
original product law is used only where time is greater than 1. This
extends no metric by declaration and retains the false longitudinal speed.
The normal axis is not in the physical source of this theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261110.SourceNativeIncomingProductMetric001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapCollarMetric SourceActualCapCoveredCollar
open SourceActualCapNativeFullMetric SourceActualCapMetricCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev OriginalIncomingCoveredProductSource (x : TargetSpectralPoint) (d : SourceWorkingDisk x) := nativeTubeSourceOpen unknotRepresentative × Completion.PositiveTime
abbrev OriginalIncomingCoveredProductModel := sourceModel.prod 𝓘(ℝ,ℝ)

def originalIncomingCoveredProduct (n : ℕ) (q : OriginalIncomingCoveredProductSource x d) :
    Complement unknotRepresentative × Completion.PositiveTime :=
  (nativeTubeCoveredParam unknotRepresentative n q.1,q.2)

theorem originalIncomingCoveredProduct_smooth (n : ℕ) :
    ContMDiff OriginalIncomingCoveredProductModel Completion.ambientEndModel ∞
      (originalIncomingCoveredProduct x d n) :=
  ((nativeTubeCoveredParam_contMDiff unknotRepresentative n).comp contMDiff_fst).prodMk contMDiff_snd

def originalIncomingCoveredFullInclusion (q : OriginalIncomingCoveredProductSource x d) : NativeFullCollarSource :=
  (q.1.val,q.2.val)

theorem originalIncomingCoveredFullInclusion_smooth :
    ContMDiff OriginalIncomingCoveredProductModel CoveredCollarModel ∞
      (originalIncomingCoveredFullInclusion x d) :=
  ((contMDiff_subtype_val (U := nativeTubeSourceOpen unknotRepresentative)).comp contMDiff_fst).prodMk
    ((contMDiff_subtype_val (U := Completion.positiveTimeOpen)).comp contMDiff_snd)

theorem originalIncomingCoveredProduct_derivative (n : ℕ) (q : OriginalIncomingCoveredProductSource x d)
    (u : TangentSpace OriginalIncomingCoveredProductModel q) :
    mfderiv OriginalIncomingCoveredProductModel Completion.ambientEndModel
      (originalIncomingCoveredProduct x d n) q u =
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam unknotRepresentative n) q.1 u.1,u.2) := by
  change mfderiv OriginalIncomingCoveredProductModel Completion.ambientEndModel
    (Prod.map (nativeTubeCoveredParam unknotRepresentative n) (id : Completion.PositiveTime → Completion.PositiveTime)) q u = _
  rw [mfderiv_prodMap
    ((nativeTubeCoveredParam_contMDiff unknotRepresentative n q.1).mdifferentiableAt (by simp))
    mdifferentiableAt_id,mfderiv_id]
  rfl

theorem originalIncomingCoveredFullInclusion_derivative (q : OriginalIncomingCoveredProductSource x d)
    (u : TangentSpace OriginalIncomingCoveredProductModel q) :
    mfderiv OriginalIncomingCoveredProductModel CoveredCollarModel
      (originalIncomingCoveredFullInclusion x d) q u =
      (nativeTubeSourceDerivativeEquiv unknotRepresentative q.1 u.1,u.2) := by
  change mfderiv OriginalIncomingCoveredProductModel CoveredCollarModel
    (Prod.map (Subtype.val : nativeTubeSourceOpen unknotRepresentative → Source)
      (Subtype.val : Completion.PositiveTime → ℝ)) q u = _
  rw [mfderiv_prodMap
    ((contMDiff_subtype_val (n := ∞) q.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) q.2).mdifferentiableAt (by simp)),
    positiveTime_val_mfderiv]
  rfl

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def originalIncomingCoveredPhysical (q : OriginalIncomingCoveredProductSource x d) : ASDGeometry.Complement S.completion :=
  nativeProductEndPoint S.completion false (originalIncomingCoveredProduct x d nu q)

theorem originalIncomingCoveredPhysical_smooth :
    ContMDiff OriginalIncomingCoveredProductModel (𝓡 4) ∞ (originalIncomingCoveredPhysical x d S) :=
  (nativeProductEndPoint_contMDiff S.completion false).comp (originalIncomingCoveredProduct_smooth x d nu)

theorem originalIncomingCoveredPhysical_derivative (q : OriginalIncomingCoveredProductSource x d)
    (u : TangentSpace OriginalIncomingCoveredProductModel q) :
    mfderiv OriginalIncomingCoveredProductModel (𝓡 4) (originalIncomingCoveredPhysical x d S) q u =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion false)
        (originalIncomingCoveredProduct x d nu q)
        (mfderiv OriginalIncomingCoveredProductModel Completion.ambientEndModel
          (originalIncomingCoveredProduct x d nu) q u) := by
  have h := mfderiv_comp q
    ((nativeProductEndPoint_contMDiff S.completion false _).mdifferentiableAt (by simp))
    ((originalIncomingCoveredProduct_smooth x d nu q).mdifferentiableAt (by simp))
  exact congrArg (fun L => L u) h

include hS in
theorem originalIncomingProduct_metric
    (p : KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative × Completion.PositiveTime)
    (ht : 1<p.2.val) (u v : TangentSpace Completion.ambientEndModel p) :
    S.metricData.metric.tensor (nativeProductEndPoint S.completion false p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion false) p u)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion false) p v) =
      u.2*v.2+patchedConeInner unknotRepresentative (nu : ℝ) p.1 u.1 v.1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [nativeProductEndPoint_mfderiv,nativeProductEndPoint_mfderiv]
  have hm := hS.metric.2.2 false (p.1.val,p.2) ht
    ((nativeOpenEnd_offAxis_iff S.completion false (p.1.val,p.2)).mpr p.1.property)
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) u.1,u.2)
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) v.1,v.2)
  change _ = _ at hm
  change _ = u.2*v.2+patchedConeInner unknotRepresentative (nu : ℝ) p.1
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1).inverse
      ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) u.1))
    ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1).inverse
      ((mfderiv (𝓡 3) (𝓡 3) Subtype.val p.1) v.1)) at hm
  rw [(boundaryInclusion_isInvertible unknotRepresentative p.1).inverse_apply_self,
    (boundaryInclusion_isInvertible unknotRepresentative p.1).inverse_apply_self] at hm
  exact hm

include hS in
theorem originalIncomingCoveredPhysical_metric (q : OriginalIncomingCoveredProductSource x d)
    (ht : 1<q.2.val) (hq : ‖q.1.val.2‖ ≤ innerRadius unknotRepresentative)
    (u v : TangentSpace OriginalIncomingCoveredProductModel q) :
    S.metricData.metric.tensor (originalIncomingCoveredPhysical x d S q)
      (mfderiv OriginalIncomingCoveredProductModel (𝓡 4) (originalIncomingCoveredPhysical x d S) q u)
      (mfderiv OriginalIncomingCoveredProductModel (𝓡 4) (originalIncomingCoveredPhysical x d S) q v) =
      nativeFullCollarTensor unknotRepresentative (originalIncomingCoveredFullInclusion x d q)
        (mfderiv OriginalIncomingCoveredProductModel CoveredCollarModel (originalIncomingCoveredFullInclusion x d) q u)
        (mfderiv OriginalIncomingCoveredProductModel CoveredCollarModel (originalIncomingCoveredFullInclusion x d) q v) := by
  rw [originalIncomingCoveredPhysical_derivative,originalIncomingCoveredPhysical_derivative]
  refine (originalIncomingProduct_metric x d S hS (originalIncomingCoveredProduct x d nu q) ht _ _).trans ?_
  rw [originalIncomingCoveredProduct_derivative,originalIncomingCoveredProduct_derivative]
  change _ + patchedConeInner unknotRepresentative (nu : ℝ)
    (nativeTubeCoveredParam unknotRepresentative nu q.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam unknotRepresentative nu) q.1 u.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam unknotRepresentative nu) q.1 v.1) = _
  rw [patchedConeInner_coveredParam unknotRepresentative hS.metric.1.ne' q.1 hq,
    originalIncomingCoveredFullInclusion_derivative,originalIncomingCoveredFullInclusion_derivative,
    nativeFullCollarTensor_apply,tubeProductConeTensor_apply,NormalCone.metric_one q.1.property.2]
  simp only [originalIncomingCoveredFullInclusion,add_assoc]

theorem incomingNativeFullCollarTensor_depth_readback (q : NativeFullCollarSource)
    (u v : TangentSpace CoveredCollarModel q) :
    nativeFullCollarTensor unknotRepresentative q u v =
      nativeFullCollarTensor unknotRepresentative (q.1,q.2-2) u v := rfl

end KnotHolonomy.ContractRevision20261110.SourceNativeIncomingProductMetric001
