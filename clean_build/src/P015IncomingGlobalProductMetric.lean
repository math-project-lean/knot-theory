import P015IncomingNativeMetricTransport
import P015IncomingOrdinaryMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open SourceActualIncomingRootTube001 SourceActualIncomingRootCollar001
open SourceActualIncomingMetricWindows001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingBoundaryNative001
open P012IncomingFrame

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingPuncturedProductInclusion (p : IncomingPuncturedCollarParameters x d) :
    IncomingNativeProduct x d := (p.1.val,p.2)

theorem incomingPuncturedProductInclusion_smooth :
    ContMDiff SphereTimeModel SphereTimeModel ∞ (incomingPuncturedProductInclusion x d) :=
  (contMDiff_subtype_val (U := complementOpen unknotRepresentative)).prodMap contMDiff_id

theorem incomingPuncturedProductInclusion_derivative (p : IncomingPuncturedCollarParameters x d)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv SphereTimeModel SphereTimeModel (incomingPuncturedProductInclusion x d) p v = v := by
  change mfderiv SphereTimeModel SphereTimeModel
    (Prod.map (Subtype.val : Complement unknotRepresentative → UnitS3) id) p v = v
  rw [mfderiv_prodMap ((contMDiff_subtype_val (n:=∞) (U := complementOpen unknotRepresentative) _).mdifferentiableAt (by simp))
    mdifferentiableAt_id,GC01.openSubtype_mfderiv_identity,mfderiv_id]
  rfl

theorem incomingPuncturedCapPoint_derivative (p : IncomingPuncturedCollarParameters x d)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv SphereTimeModel (𝓡 4) (incomingPuncturedCapPoint x d) p v =
      mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d) (p.1.val,p.2) v := by
  have h := mfderiv_comp_apply p
    (((incomingAttachmentCapPoint_smooth x d) _).mdifferentiableAt (by simp))
    (((incomingPuncturedProductInclusion_smooth x d) p).mdifferentiableAt (by simp)) v
  rw [incomingPuncturedProductInclusion_derivative] at h
  exact h

theorem incomingNativeProductTensor_punctured {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)
    (p : IncomingPuncturedCollarParameters x d)
    (ht : p.2.val < incomingMetricUniformWidth x d)
    (u v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    incomingNativeProductTensor x d S hn (p.1.val,p.2) u v =
      u.2*v.2 + patchedConeInner unknotRepresentative (n:ℝ) (incomingNativeBoundaryMap n p.1)
        (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) p.1 u.1)
        (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) p.1 v.1) := by
  have h := incomingPuncturedGlobalMetric_product x d S hS hn p ht u v
  rw [incomingPuncturedCapPoint_derivative,incomingPuncturedCapPoint_derivative] at h
  exact h

/-- Both tangent slots of the actual full native metric are independent of the raw end time.
The proof uses the original native root cover at axis points and the original physical metric elsewhere. -/
theorem incomingNativeProductTensor_time_transport {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)
    (y : UnitS3) (t t' : capAttachmentTimeOpen x d)
    (ht : t.val < incomingMetricUniformWidth x d)
    (ht' : t'.val < incomingMetricUniformWidth x d)
    (u v : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    incomingNativeProductTensor x d S hn (y,t) (u,a) (v,b) =
      incomingNativeProductTensor x d S hn (y,t') (u,0) (v,0) + a*b := by
  by_cases hy : y ∈ range unknotRepresentative
  · let z := incomingAttachmentCapPoint x d (y,t)
    have hz : z ∈ incomingAttachmentCapImage x d := ⟨(y,t),rfl⟩
    have ha : z ∈ incomingCapDivisor :=
      (incomingCapPoint_divisor_iff (capAttachmentWidth x d) (capAttachmentWidth_pos x d) (y,t)).mpr hy
    obtain ⟨s₀,hs⟩ := incomingRootMetricFullOpen_axis_cover x d n hn z hz ha
    obtain ⟨hroot,hr⟩ := (incomingRootMetricFullOpen_iff x d n hn s₀ z).mp hs
    let F := incomingRootCollarDiffeomorph x d n hn s₀
    let q := F.symm ⟨z,hroot⟩
    have hcap : incomingRootCollarPoint x d n hn s₀ q = z :=
      congrArg Subtype.val (F.apply_symm_apply ⟨z,hroot⟩)
    have hp : incomingRootCollarSphereTime x d n hn s₀ q = (y,t) :=
      (incomingAttachmentCapPoint_isOpenEmbedding x d).injective hcap
    have hb : incomingRootBoundaryMap n hn s₀ q.1 = y := congrArg Prod.fst hp
    have h := incomingNativeProductTensor_root_time_transport x d S hS hn s₀ q.1 t t'
      ht ht' hr u v a b
    rw [hb] at h
    exact h
  · let yp : Complement unknotRepresentative := ⟨y,hy⟩
    have h := incomingNativeProductTensor_punctured x d S hS hn (yp,t) ht (u,a) (v,b)
    have h' := incomingNativeProductTensor_punctured x d S hS hn (yp,t') ht' (u,0) (v,0)
    change incomingNativeProductTensor x d S hn (y,t) (u,a) (v,b) = _ at h
    change incomingNativeProductTensor x d S hn (y,t') (u,0) (v,0) = _ at h'
    rw [h,h']
    ring

/-- A fixed actual accepted slice, chosen strictly within the original uniform window. -/
def incomingBoundaryReferenceTime : capAttachmentTimeOpen x d :=
  ⟨capAttachmentWidth x d / 8,by
    have hb := capAttachmentWidth_pos x d
    change 0 < capAttachmentWidth x d / 8 ∧ capAttachmentWidth x d / 8 < capAttachmentWidth x d
    constructor <;> linarith⟩

theorem incomingBoundaryReferenceTime_small :
    (incomingBoundaryReferenceTime x d).val < incomingMetricUniformWidth x d := by
  change capAttachmentWidth x d / 8 < capAttachmentWidth x d / 4
  linarith [capAttachmentWidth_pos x d]

/-- One actual native boundary tensor, obtained from the same cap metric on a fixed slice. -/
def incomingNativeBoundaryTensor {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n) (y : UnitS3) :
    TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ :=
  let J := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  (ContinuousLinearMap.precomp ℝ J).comp
    ((incomingNativeProductTensor x d S hn (y,incomingBoundaryReferenceTime x d)).comp J)

/-- The actual original incoming metric is exactly gY + ds² on the full native product window. -/
theorem incomingNativeProductTensor_product {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)
    (p : IncomingNativeProduct x d) (ht : p.2.val < incomingMetricUniformWidth x d)
    (u v : TangentSpace SphereTimeModel p) :
    incomingNativeProductTensor x d S hn p u v =
      incomingNativeBoundaryTensor x d S hn p.1 u.1 v.1 + u.2*v.2 :=
  incomingNativeProductTensor_time_transport x d S hS hn p.1 p.2
    (incomingBoundaryReferenceTime x d) ht (incomingBoundaryReferenceTime_small x d)
    u.1 v.1 u.2 v.2

#print axioms incomingNativeProductTensor_time_transport
#print axioms incomingNativeProductTensor_product

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
