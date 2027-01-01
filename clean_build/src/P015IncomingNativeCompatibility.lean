import P015IncomingProductSmooth
import P012IncomingNativeAccessors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open GG01 GG02 GG25Canonical Window812

set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)}
  {p : Completion.Surface d.disk} {a : axisPlane}
  (N : P012IncomingSelection x d S p a) (q₀ : axisBox a N.radius)

/-- The literal native target chart used by the same D5 selection. -/
def incomingD5CapChart := incoming872CoordinateChart (incoming773LiftPoint x d n (N.L q₀))
  original891TargetFrame

def incomingD5CoordinatePair :=
  coordinate880Partial q₀
    (fun q : axisBox a N.radius => original891SourceFrame.symm (originalBoxPos q))
    (original891SourceFrame.symm.toHomeomorph.isOpenEmbedding.comp
      (original786_fullBox_openEmbedding a N.radius))
    (fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q))
    N.embedding (incomingD5CapChart N q₀)

def incomingD5SourceOpen : TopologicalSpace.Opens (Model 4) :=
  ⟨original891SourceFrame '' N.nativeDomain q₀,N.nativeOpenSource q₀⟩

def incomingD5TargetOpen : TopologicalSpace.Opens incomingCapBall :=
  ⟨incomingD5CapChart N q₀ '' (incomingD5CoordinatePair N q₀ '' N.nativeDomain q₀),
    N.nativeOpenTarget q₀⟩

theorem incomingD5Source_mem (q : GC03.Coord 4) (hq : q ∈ N.nativeDomain q₀) :
    q ∈ (incomingD5CoordinatePair N q₀).source :=
  (N.nativeFourCoordinates q₀).2.2.1 hq

theorem incomingD5Forward_apply (q : GC03.Coord 4) :
    N.nativeForward q₀ (original891SourceFrame q) =
      incomingD5CapChart N q₀ (incomingD5CoordinatePair N q₀ q) := by
  change incomingD5CapChart N q₀
    (incomingD5CoordinatePair N q₀ (original891SourceFrame.symm (original891SourceFrame q))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem incomingD5Forward_mem (v : incomingD5SourceOpen N q₀) :
    N.nativeForward q₀ v.val ∈ incomingD5TargetOpen N q₀ := by
  obtain ⟨q,hq,hv⟩ := v.property
  rw [←hv]
  exact ⟨incomingD5CoordinatePair N q₀ q,⟨q,hq,rfl⟩,(incomingD5Forward_apply N q₀ q).symm⟩

theorem incomingD5Inverse_mem (v : incomingD5TargetOpen N q₀) :
    N.nativeInverse q₀ v.val ∈ incomingD5SourceOpen N q₀ := by
  obtain ⟨z,⟨q,hq,rfl⟩,hv⟩ := v.property
  rw [←hv]
  rw [←incomingD5Forward_apply N q₀ q]
  have h := N.nativeLeftInv q₀ ⟨q,hq,rfl⟩
  change N.nativeInverse q₀ (N.nativeForward q₀ (original891SourceFrame q)) =
    original891SourceFrame q at h
  rw [h]
  exact ⟨q,hq,rfl⟩

theorem incomingD5Target_is_lift (v : incomingD5TargetOpen N q₀) :
    ∃ q : axisBox a N.radius, incoming773LiftPoint x d n (N.L q) = v.val := by
  obtain ⟨z,⟨q,hq,rfl⟩,hv⟩ := v.property
  rw [←hv]
  have hp := (incomingD5CoordinatePair N q₀).map_source (incomingD5Source_mem N q₀ q hq)
  exact ((coordinate880_target_iff q₀
    (fun q : axisBox a N.radius => original891SourceFrame.symm (originalBoxPos q))
    (original891SourceFrame.symm.toHomeomorph.isOpenEmbedding.comp
      (original786_fullBox_openEmbedding a N.radius))
    (fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q))
    N.embedding (incomingD5CapChart N q₀) _).mp hp).2

theorem incomingD5Target_annular (v : incomingD5TargetOpen N q₀) :
    v.val.val ∈ incomingAnnulus := by
  obtain ⟨q,hq⟩ := incomingD5Target_is_lift N q₀ v
  rw [←hq]
  change dist (incoming773LiftPoint x d n (N.L q)).val (0 : E4) ∈ Ioo (1/2 : ℝ) 1
  rw [dist_zero_right,incomingSeamLift_norm]
  exact incomingProductRadius_bounds x d (N.L q).val.1.2

def incomingD5TargetAnnulus (v : incomingD5TargetOpen N q₀) : incomingAnnulus :=
  ⟨v.val.val,incomingD5Target_annular N q₀ v⟩

theorem incomingD5TargetAnnulus_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingD5TargetAnnulus N q₀) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingAnnulus _).mp
  exact (contMDiff_subtype_val (U := incomingCapBall)).comp
    (contMDiff_subtype_val (U := incomingD5TargetOpen N q₀))

def incomingD5ForwardOn (v : incomingD5SourceOpen N q₀) : incomingD5TargetOpen N q₀ :=
  ⟨N.nativeForward q₀ v.val,incomingD5Forward_mem N q₀ v⟩

def incomingD5InverseOn (v : incomingD5TargetOpen N q₀) : incomingD5SourceOpen N q₀ :=
  ⟨N.nativeInverse q₀ v.val,incomingD5Inverse_mem N q₀ v⟩

theorem incomingD5ForwardOn_smooth :
    ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ (incomingD5ForwardOn N q₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingD5TargetOpen N q₀) _).mp
  exact (N.nativeSmoothForward q₀).comp_contMDiff
    (contMDiff_subtype_val (U := incomingD5SourceOpen N q₀)) (fun v => v.property)

theorem incomingD5InverseOn_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,Model 4) ∞ (incomingD5InverseOn N q₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingD5SourceOpen N q₀) _).mp
  exact (N.nativeSmoothInverse q₀).comp_contMDiff
    (contMDiff_subtype_val (U := incomingD5TargetOpen N q₀)) (fun v => v.property)

/-- Original native source coordinates, now read in the full native product cylinder. -/
def incomingD5ProductForward (v : incomingD5SourceOpen N q₀) : IncomingNativeProduct x d :=
  incomingAnnulusToProduct x d (incomingD5TargetAnnulus N q₀ (incomingD5ForwardOn N q₀ v))

theorem incomingD5ProductForward_smooth :
    ContMDiff 𝓘(ℝ,Model 4) SphereTimeModel ∞ (incomingD5ProductForward N q₀) :=
  (incomingAnnulusToProduct_smooth x d).comp
    ((incomingD5TargetAnnulus_smooth N q₀).comp (incomingD5ForwardOn_smooth N q₀))

theorem incomingD5ProductForward_cap (v : incomingD5SourceOpen N q₀) :
    incomingAttachmentCapPoint x d (incomingD5ProductForward N q₀ v) = N.nativeForward q₀ v.val := by
  apply Subtype.ext
  exact incomingAnnulusToProduct_cap x d _

def incomingD5ProductOpen : TopologicalSpace.Opens (IncomingNativeProduct x d) :=
  ⟨incomingAttachmentCapPoint x d ⁻¹' incomingD5TargetOpen N q₀,
    (incomingD5TargetOpen N q₀).isOpen.preimage (incomingAttachmentCapPoint_smooth x d).continuous⟩

def incomingD5ProductForwardOn (v : incomingD5SourceOpen N q₀) : incomingD5ProductOpen N q₀ :=
  ⟨incomingD5ProductForward N q₀ v,by
    change incomingAttachmentCapPoint x d (incomingD5ProductForward N q₀ v) ∈ incomingD5TargetOpen N q₀
    rw [incomingD5ProductForward_cap]
    exact incomingD5Forward_mem N q₀ v⟩

def incomingD5ProductCap (v : incomingD5ProductOpen N q₀) : incomingD5TargetOpen N q₀ :=
  ⟨incomingAttachmentCapPoint x d v.val,v.property⟩

def incomingD5ProductInverseOn (v : incomingD5ProductOpen N q₀) : incomingD5SourceOpen N q₀ :=
  incomingD5InverseOn N q₀ (incomingD5ProductCap N q₀ v)

theorem incomingD5ProductForwardOn_smooth :
    ContMDiff 𝓘(ℝ,Model 4) SphereTimeModel ∞ (incomingD5ProductForwardOn N q₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingD5ProductOpen N q₀) _).mp
  exact incomingD5ProductForward_smooth N q₀

theorem incomingD5ProductCap_smooth :
    ContMDiff SphereTimeModel (𝓡 4) ∞ (incomingD5ProductCap N q₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingD5TargetOpen N q₀) _).mp
  exact (incomingAttachmentCapPoint_smooth x d).comp
    (contMDiff_subtype_val (U := incomingD5ProductOpen N q₀))

theorem incomingD5ProductInverseOn_smooth :
    ContMDiff SphereTimeModel 𝓘(ℝ,Model 4) ∞ (incomingD5ProductInverseOn N q₀) :=
  (incomingD5InverseOn_smooth N q₀).comp (incomingD5ProductCap_smooth N q₀)

theorem incomingD5Product_leftInv (v : incomingD5SourceOpen N q₀) :
    incomingD5ProductInverseOn N q₀ (incomingD5ProductForwardOn N q₀ v) = v := by
  apply Subtype.ext
  change N.nativeInverse q₀ (incomingAttachmentCapPoint x d (incomingD5ProductForward N q₀ v)) = v.val
  rw [incomingD5ProductForward_cap]
  exact N.nativeLeftInv q₀ v.property

theorem incomingD5Product_rightInv (v : incomingD5ProductOpen N q₀) :
    incomingD5ProductForwardOn N q₀ (incomingD5ProductInverseOn N q₀ v) = v := by
  apply Subtype.ext
  apply (incomingAttachmentCapPoint_isOpenEmbedding x d).injective
  change incomingAttachmentCapPoint x d
    (incomingD5ProductForward N q₀ (incomingD5ProductInverseOn N q₀ v)) = incomingAttachmentCapPoint x d v.val
  rw [incomingD5ProductForward_cap]
  exact N.nativeRightInv q₀ v.property

/-- The same D5 chart and native lift give a genuine smooth product chart on the full axis. -/
def incomingD5ProductHomeomorph : incomingD5SourceOpen N q₀ ≃ₜ incomingD5ProductOpen N q₀ where
  toFun := incomingD5ProductForwardOn N q₀
  invFun := incomingD5ProductInverseOn N q₀
  left_inv := incomingD5Product_leftInv N q₀
  right_inv := incomingD5Product_rightInv N q₀
  continuous_toFun := (incomingD5ProductForwardOn_smooth N q₀).continuous
  continuous_invFun := (incomingD5ProductInverseOn_smooth N q₀).continuous

theorem incomingD5Source_center : originalBoxPos q₀ ∈ incomingD5SourceOpen N q₀ :=
  ⟨original891SourceFrame.symm (originalBoxPos q₀),(N.nativeFourCoordinates q₀).2.1,
    original891SourceFrame.apply_symm_apply _⟩

theorem incomingD5Forward_original (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ incomingD5SourceOpen N q₀) :
    N.nativeForward q₀ (originalBoxPos q) = incoming773LiftPoint x d n (N.L q) := by
  have hq' : original891SourceFrame.symm (originalBoxPos q) ∈ N.nativeDomain q₀ := by
    obtain ⟨z,hz,he⟩ := hq
    rw [←he,ContinuousLinearEquiv.symm_apply_apply]
    exact hz
  have src := incomingD5Source_mem N q₀ _ hq'
  let s₀ := fun q : axisBox a N.radius => original891SourceFrame.symm (originalBoxPos q)
  let hs₀ := original891SourceFrame.symm.toHomeomorph.isOpenEmbedding.comp
    (original786_fullBox_openEmbedding a N.radius)
  let t₀ := fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q)
  obtain ⟨q',he,ht⟩ := (coordinate880_source_iff q₀ s₀ hs₀ t₀ N.embedding
    (incomingD5CapChart N q₀) (s₀ q)).mp src
  have same : q'=q := hs₀.injective he
  subst q'
  have read := coordinate880_forward_readback q₀ s₀ hs₀ t₀ N.embedding
    (incomingD5CapChart N q₀) q ht
  change incomingD5CapChart N q₀
    (coordinate880Partial q₀ s₀ hs₀ t₀ N.embedding (incomingD5CapChart N q₀) (s₀ q)) = t₀ q
  exact (congrArg (incomingD5CapChart N q₀) read.2.1).trans
    ((incomingD5CapChart N q₀).right_inv ht)

theorem incomingD5ProductForward_original (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ incomingD5SourceOpen N q₀) :
    incomingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩ = incomingSeamToProduct x d n (N.L q) := by
  apply (incomingAttachmentCapPoint_isOpenEmbedding x d).injective
  rw [incomingD5ProductForward_cap,incomingSeamToProduct_cap]
  exact incomingD5Forward_original N q₀ q hq

theorem incomingD5ProductForward_sameClock (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ incomingD5SourceOpen N q₀) :
    (incomingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩).2 = (N.L q).val.1.2 := by
  rw [incomingD5ProductForward_original]
  rfl

theorem incomingD5Product_tangent_leftInv (q : incomingD5SourceOpen N q₀)
    (v : Model 4) :
    mfderiv SphereTimeModel 𝓘(ℝ,Model 4) (incomingD5ProductInverseOn N q₀)
      (incomingD5ProductForwardOn N q₀ q)
      (mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (incomingD5ProductForwardOn N q₀) q v) = v := by
  have hc : incomingD5ProductInverseOn N q₀ ∘ incomingD5ProductForwardOn N q₀ = id :=
    funext (incomingD5Product_leftInv N q₀)
  have hd := mfderiv_comp_apply q
    ((incomingD5ProductInverseOn_smooth N q₀ _).mdifferentiableAt (by simp))
    ((incomingD5ProductForwardOn_smooth N q₀ q).mdifferentiableAt (by simp)) v
  rw [hc,mfderiv_id] at hd
  exact hd.symm

theorem incomingD5Product_tangent_rightInv (q : incomingD5ProductOpen N q₀)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (incomingD5ProductForwardOn N q₀)
      (incomingD5ProductInverseOn N q₀ q)
      (mfderiv SphereTimeModel 𝓘(ℝ,Model 4) (incomingD5ProductInverseOn N q₀) q v) = v := by
  have hc : incomingD5ProductForwardOn N q₀ ∘ incomingD5ProductInverseOn N q₀ = id :=
    funext (incomingD5Product_rightInv N q₀)
  have hd := mfderiv_comp_apply q
    ((incomingD5ProductForwardOn_smooth N q₀ _).mdifferentiableAt (by simp))
    ((incomingD5ProductInverseOn_smooth N q₀ q).mdifferentiableAt (by simp)) v
  rw [hc,mfderiv_id] at hd
  exact hd.symm

theorem incomingD5Product_tangent_bothSlots (q : incomingD5SourceOpen N q₀)
    (u v : Model 4) :
    (mfderiv SphereTimeModel 𝓘(ℝ,Model 4) (incomingD5ProductInverseOn N q₀)
      (incomingD5ProductForwardOn N q₀ q)
      (mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (incomingD5ProductForwardOn N q₀) q u) = u) ∧
    (mfderiv SphereTimeModel 𝓘(ℝ,Model 4) (incomingD5ProductInverseOn N q₀)
      (incomingD5ProductForwardOn N q₀ q)
      (mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (incomingD5ProductForwardOn N q₀) q v) = v) :=
  ⟨incomingD5Product_tangent_leftInv N q₀ q u,incomingD5Product_tangent_leftInv N q₀ q v⟩

/-- Every finite tangent regularity order is inherited by the actual D5-to-product maps. -/
theorem incomingD5Product_tangent_allFinite (k : ℕ) :
    ContMDiff 𝓘(ℝ,Model 4).tangent SphereTimeModel.tangent k
      (tangentMap 𝓘(ℝ,Model 4) SphereTimeModel (incomingD5ProductForwardOn N q₀)) ∧
    ContMDiff SphereTimeModel.tangent 𝓘(ℝ,Model 4).tangent k
      (tangentMap SphereTimeModel 𝓘(ℝ,Model 4) (incomingD5ProductInverseOn N q₀)) := by
  constructor
  · exact (incomingD5ProductForwardOn_smooth N q₀).contMDiff_tangentMap (by simp)
  · exact (incomingD5ProductInverseOn_smooth N q₀).contMDiff_tangentMap (by simp)

#print axioms incomingD5ProductForward_smooth
#print axioms incomingD5ProductForward_cap
#print axioms incomingD5ProductHomeomorph
#print axioms incomingD5ProductInverseOn_smooth
#print axioms incomingD5ProductForward_sameClock
#print axioms incomingD5Product_tangent_leftInv
#print axioms incomingD5Product_tangent_rightInv
#print axioms incomingD5Product_tangent_allFinite

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
