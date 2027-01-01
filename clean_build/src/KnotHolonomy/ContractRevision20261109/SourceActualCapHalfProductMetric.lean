import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeHalfMetric

/-! The SAME original S metric on an actual half-collar, including time
zero and excluding only the normal axis in the original physical map.
The native full metric is its exact pullback in the inner original tube.
The derivative of Icc inclusion is retained explicitly, not replaced by 1. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapHalfProductMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceActualCapIntrinsicCollar
open SourceActualCapCollarMetric SourceActualCapMetricCalculus SourceActualCapCoveredCollar
open SourceActualCapNativeFullMetric SourceActualCapCoveredDerivative

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapHalfCoveredSource := nativeTubeSourceOpen d.representative × CapCollarTime x d
abbrev HalfCoveredModel := sourceModel.prod (𝓡∂ 1)

def capHalfCoveredTime (t : CapCollarTime x d) : Completion.PositiveTime :=
  ⟨2+t.val,by change 0 < 2+t.val; linarith [t.property.1]⟩

theorem capHalfCoveredTime_smooth :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (capHalfCoveredTime x d) := by
  apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
  exact contMDiff_const.add contMDiff_subtypeVal_Icc

theorem capHalfCoveredTime_derivative (t : CapCollarTime x d)
    (v : TangentSpace (𝓡∂ 1) t) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (capHalfCoveredTime x d) t v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : CapCollarTime x d → ℝ) t v := by
  have hg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun r : ℝ => 2+r) :=
    contMDiff_const.add contMDiff_id
  have hD : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun r : ℝ => 2+r) t.val =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun r : ℝ => 2+r) t.val = ContinuousLinearMap.id ℝ ℝ
    simpa only [Pi.add_def,id_eq,zero_add] using
      ((hasFDerivAt_const (x := t.val) (2 : ℝ)).add (hasFDerivAt_id t.val)).fderiv
  have he : (Subtype.val : Completion.PositiveTime → ℝ) ∘ capHalfCoveredTime x d =
      (fun r : ℝ => 2+r) ∘ (Subtype.val : CapCollarTime x d → ℝ) := rfl
  have h := congrArg (fun f : CapCollarTime x d → ℝ =>
    (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) f t v : ℝ)) he
  rw [mfderiv_comp t
      ((contMDiff_subtype_val (n := ∞) (capHalfCoveredTime x d t)).mdifferentiableAt (by simp))
      ((capHalfCoveredTime_smooth x d t).mdifferentiableAt (by simp)),
    mfderiv_comp t ((hg t.val).mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal_Icc (n := ∞) t).mdifferentiableAt (by simp)),
    positiveTime_val_mfderiv,hD] at h
  exact h

def capHalfCoveredProduct (n : ℕ) (q : CapHalfCoveredSource x d) :
    Complement d.representative × Completion.PositiveTime :=
  (nativeTubeCoveredParam d.representative n q.1,capHalfCoveredTime x d q.2)

theorem capHalfCoveredProduct_smooth (n : ℕ) :
    ContMDiff HalfCoveredModel Completion.ambientEndModel ∞ (capHalfCoveredProduct x d n) :=
  ((nativeTubeCoveredParam_contMDiff d.representative n).comp contMDiff_fst).prodMk
    ((capHalfCoveredTime_smooth x d).comp contMDiff_snd)

def capHalfCoveredInclusion (q : CapHalfCoveredSource x d) : NativeFullCollarSource :=
  (q.1.val,q.2.val)

theorem capHalfCoveredInclusion_smooth :
    ContMDiff HalfCoveredModel CoveredCollarModel ∞ (capHalfCoveredInclusion x d) :=
  ((contMDiff_subtype_val (U := nativeTubeSourceOpen d.representative)).comp contMDiff_fst).prodMk
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

theorem capHalfCoveredProduct_derivative (n : ℕ) (q : CapHalfCoveredSource x d)
    (u : TangentSpace HalfCoveredModel q) :
    mfderiv HalfCoveredModel Completion.ambientEndModel (capHalfCoveredProduct x d n) q u =
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative n) q.1 u.1,
        mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : CapCollarTime x d → ℝ) q.2 u.2) := by
  change mfderiv HalfCoveredModel Completion.ambientEndModel
    (Prod.map (nativeTubeCoveredParam d.representative n) (capHalfCoveredTime x d)) q u = _
  rw [mfderiv_prodMap
    ((nativeTubeCoveredParam_contMDiff d.representative n q.1).mdifferentiableAt (by simp))
    ((capHalfCoveredTime_smooth x d q.2).mdifferentiableAt (by simp))]
  exact Prod.ext rfl (capHalfCoveredTime_derivative x d q.2 u.2)

theorem capHalfCoveredInclusion_derivative (q : CapHalfCoveredSource x d)
    (u : TangentSpace HalfCoveredModel q) :
    mfderiv HalfCoveredModel CoveredCollarModel (capHalfCoveredInclusion x d) q u =
      (nativeTubeSourceDerivativeEquiv d.representative q.1 u.1,
        mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : CapCollarTime x d → ℝ) q.2 u.2) := by
  change mfderiv HalfCoveredModel CoveredCollarModel
    (Prod.map (Subtype.val : nativeTubeSourceOpen d.representative → Source)
      (Subtype.val : CapCollarTime x d → ℝ)) q u = _
  rw [mfderiv_prodMap
    ((contMDiff_subtype_val (n := ∞) q.1).mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal_Icc (n := ∞) q.2).mdifferentiableAt (by simp))]
  rfl

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def capHalfCoveredPhysical (q : CapHalfCoveredSource x d) : ASDGeometry.Complement S.completion :=
  nativeProductEndPoint S.completion true (capHalfCoveredProduct x d nu q)

theorem capHalfCoveredPhysical_smooth :
    ContMDiff HalfCoveredModel (𝓡 4) ∞ (capHalfCoveredPhysical x d S) :=
  (nativeProductEndPoint_contMDiff S.completion true).comp (capHalfCoveredProduct_smooth x d nu)

theorem capHalfCoveredPhysical_derivative (q : CapHalfCoveredSource x d)
    (u : TangentSpace HalfCoveredModel q) :
    mfderiv HalfCoveredModel (𝓡 4) (capHalfCoveredPhysical x d S) q u =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true)
        (capHalfCoveredProduct x d nu q)
        (mfderiv HalfCoveredModel Completion.ambientEndModel (capHalfCoveredProduct x d nu) q u) := by
  have h := mfderiv_comp q
    ((nativeProductEndPoint_contMDiff S.completion true _).mdifferentiableAt (by simp))
    ((capHalfCoveredProduct_smooth x d nu q).mdifferentiableAt (by simp))
  exact congrArg (fun L => L u) h

include hS in
/-- Literal original metric equality, including the actual half-collar time boundary. -/
theorem capHalfCoveredPhysical_metric (q : CapHalfCoveredSource x d)
    (hq : ‖q.1.val.2‖ ≤ innerRadius d.representative)
    (u v : TangentSpace HalfCoveredModel q) :
    S.metricData.metric.tensor (capHalfCoveredPhysical x d S q)
      (mfderiv HalfCoveredModel (𝓡 4) (capHalfCoveredPhysical x d S) q u)
      (mfderiv HalfCoveredModel (𝓡 4) (capHalfCoveredPhysical x d S) q v) =
      nativeFullCollarTensor d.representative (capHalfCoveredInclusion x d q)
        (mfderiv HalfCoveredModel CoveredCollarModel (capHalfCoveredInclusion x d) q u)
        (mfderiv HalfCoveredModel CoveredCollarModel (capHalfCoveredInclusion x d) q v) := by
  have ht : 1 < (capHalfCoveredProduct x d nu q).2.val := by
    change 1 < 2+q.2.val
    linarith [q.2.property.1]
  rw [capHalfCoveredPhysical_derivative,capHalfCoveredPhysical_derivative]
  refine (originalProduct_metric x d S hS (capHalfCoveredProduct x d nu q) ht _ _).trans ?_
  rw [capHalfCoveredProduct_derivative,capHalfCoveredProduct_derivative]
  change _ + patchedConeInner d.representative (nu : ℝ)
    (nativeTubeCoveredParam d.representative nu q.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative nu) q.1 u.1)
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative nu) q.1 v.1) = _
  rw [patchedConeInner_coveredParam d.representative hS.metric.1.ne' q.1 hq,
    capHalfCoveredInclusion_derivative,capHalfCoveredInclusion_derivative,
    nativeFullCollarTensor_apply,tubeProductConeTensor_apply,NormalCone.metric_one q.1.property.2]
  simp only [capHalfCoveredInclusion,add_assoc]

#print axioms capHalfCoveredTime_derivative
#print axioms capHalfCoveredPhysical_metric
end KnotHolonomy.ContractRevision20261109.SourceActualCapHalfProductMetric
