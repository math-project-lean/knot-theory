import P015OutgoingBoundary
import P015CoverHomotopyTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualCapCollarHomotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement
open GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

abbrev OutgoingParameter := UnitS3 × capAttachmentTimeOpen x d

/-- The literal preimage of the actual physical attachment collar, retaining every sheet and axis. -/
abbrev OutgoingFilledCapCollar :=
  {c : CapFilledCarrier x d n // ∃ b : OutgoingParameter x d,
    (capBranchedProjection x d n c).val = (capAttachmentCapPoint x d b).val}

def outgoingGraphToCap (z : ActualOutgoingFilledSeam x d n) : OutgoingFilledCapCollar x d n :=
  ⟨z.val.2, z.val.1, z.property⟩

theorem outgoingGraphToCap_bijective : Bijective (outgoingGraphToCap x d n) := by
  constructor
  · intro z w h
    have hc : z.val.2 = w.val.2 := congrArg Subtype.val h
    apply Subtype.ext
    refine Prod.ext ?_ hc
    apply (capAttachmentCapPoint_isOpenEmbedding x d).injective
    apply Subtype.ext
    exact z.property.symm.trans ((congrArg (fun c => (capBranchedProjection x d n c).val) hc).trans w.property)
  · intro c
    obtain ⟨b, hb⟩ := c.property
    exact ⟨⟨(b, c.val), hb⟩, rfl⟩

def outgoingGraphCapEquiv : ActualOutgoingFilledSeam x d n ≃ OutgoingFilledCapCollar x d n :=
  Equiv.ofBijective (outgoingGraphToCap x d n) (outgoingGraphToCap_bijective x d n)

@[simp] theorem outgoingGraphCapEquiv_symm_cap (c : OutgoingFilledCapCollar x d n) :
    ((outgoingGraphCapEquiv x d n).symm c).val.2 = c.val :=
  congrArg Subtype.val ((outgoingGraphCapEquiv x d n).apply_symm_apply c)

theorem outgoingGraphCapEquiv_symm_continuous : Continuous (outgoingGraphCapEquiv x d n).symm := by
  have hc : Continuous (fun c : OutgoingFilledCapCollar x d n =>
      ((outgoingGraphCapEquiv x d n).symm c).val.2) := by
    simpa only [outgoingGraphCapEquiv_symm_cap] using
      (continuous_subtype_val : Continuous (Subtype.val : OutgoingFilledCapCollar x d n → _))
  have hb : Continuous (fun c : OutgoingFilledCapCollar x d n =>
      ((outgoingGraphCapEquiv x d n).symm c).val.1) := by
    apply (capAttachmentCapPoint_isOpenEmbedding x d).isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_induced_rng.mpr
    have hval : (fun c : OutgoingFilledCapCollar x d n =>
        (capAttachmentCapPoint x d ((outgoingGraphCapEquiv x d n).symm c).val.1).val) =
      (fun c => (capBranchedProjection x d n c.val).val) := by
      funext c
      rw [← ((outgoingGraphCapEquiv x d n).symm c).property, outgoingGraphCapEquiv_symm_cap]
    change Continuous (fun c : OutgoingFilledCapCollar x d n =>
      (capAttachmentCapPoint x d ((outgoingGraphCapEquiv x d n).symm c).val.1).val)
    rw [hval]
    exact continuous_subtype_val.comp ((capBranchedProjection_continuous x d n).comp continuous_subtype_val)
  exact (hb.prodMk hc).subtype_mk _

/-- All-point graph elimination in the original filled cap. -/
def outgoingGraphCapHomeomorph : ActualOutgoingFilledSeam x d n ≃ₜ OutgoingFilledCapCollar x d n where
  toEquiv := outgoingGraphCapEquiv x d n
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := outgoingGraphCapEquiv_symm_continuous x d n

@[simp] theorem outgoingGraphCapHomeomorph_cap (z : ActualOutgoingFilledSeam x d n) :
    (outgoingGraphCapHomeomorph x d n z).val = z.val.2 := rfl

@[simp] theorem outgoingGraphCapHomeomorph_actual_parameter (z : ActualOutgoingFilledSeam x d n) :
    (capBranchedProjection x d n (outgoingGraphCapHomeomorph x d n z).val).val =
      (capAttachmentCapPoint x d z.val.1).val := z.property

abbrev OutgoingRegularSeam :=
  {z : ActualOutgoingFilledSeam x d n // z.val.1.1 ∉ range d.representative}

abbrev OutgoingRegularInitialPullback := GG41CoverTransport.Pullback (capCyclicCoverProjection x d n)
  ((sourceCapBoundaryInclusion x d).comp (ContinuousMap.fst : C(trueCapParam x d, Complement d.representative)))

abbrev OutgoingRegularInteriorPullback :=
  GG41CoverTransport.Pullback (capCyclicCoverProjection x d n) (trueCapInterior x d)

def outgoingRegularInitialReorder :
    GG22.ActualBoundaryCover x d n × capAttachmentTimeOpen x d ≃ₜ OutgoingRegularInitialPullback x d n where
  toFun z := ⟨((z.1.val.2, z.2), z.1.val.1), z.1.property⟩
  invFun z := (⟨(z.val.2, z.val.1.1), z.property⟩, z.val.1.2)
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The original regular cap cover transported along the actual cap flow, preserving the raw parameter. -/
def outgoingRegularTransport : OutgoingRegularInitialPullback x d n ≃ₜ OutgoingRegularInteriorPullback x d n :=
  GG41CoverTransport.homeomorph (capCyclicCoverProjection x d n)
    (capCyclicCoverProjection_isCovering x d n) (actualCollarToBoundary x d)

@[simp] theorem outgoingRegularTransport_parameter (z : OutgoingRegularInitialPullback x d n) :
    (outgoingRegularTransport x d n z).val.1 = z.val.1 := rfl

def outgoingRegularIntoSeam (z : OutgoingRegularInteriorPullback x d n) : OutgoingRegularSeam x d n :=
  ⟨⟨((z.val.1.1.val, z.val.1.2), capCoverInclusion x d n z.val.2), by
    calc
      (capBranchedProjection x d n (capCoverInclusion x d n z.val.2)).val =
          (capCyclicCoverProjection x d n z.val.2).val.val := rfl
      _ = (trueCapInterior x d z.val.1).val.val :=
        congrArg (fun q : SourceCapComplement x d => q.val.val) z.property
      _ = (capAttachmentCapPoint x d (z.val.1.1.val, z.val.1.2)).val :=
        actualInteriorPosting x d z.val.1⟩, z.val.1.1.property⟩

theorem outgoingRegularIntoSeam_bijective : Bijective (outgoingRegularIntoSeam x d n) := by
  constructor
  · intro a b h
    have hb := congrArg (fun z : OutgoingRegularSeam x d n => z.val.val.1) h
    have hc := congrArg (fun z : OutgoingRegularSeam x d n => z.val.val.2) h
    apply Subtype.ext
    refine Prod.ext ?_ ((capCoverInclusion_injective x d n) hc)
    refine Prod.ext ?_ (congrArg (fun z : OutgoingParameter x d => z.2) hb)
    exact Subtype.ext (congrArg (fun z : OutgoingParameter x d => z.1) hb)
  · rintro ⟨⟨⟨⟨q,s⟩, c⟩, hc⟩, hq⟩
    let b : trueCapParam x d := (⟨q, hq⟩, s)
    cases c with
    | inl e =>
      have he : capCyclicCoverProjection x d n e = trueCapInterior x d b := by
        apply Subtype.ext
        apply Subtype.ext
        exact hc.trans (actualInteriorPosting x d b).symm
      exact ⟨⟨(b,e),he⟩,rfl⟩
    | inr p =>
      have hd : (capBranchedProjection x d n (capBranchInclusion x d n p)).val ∈ sourceCapDivisor x d :=
        (capBranchedProjection_divisor_iff x d n _).2 ⟨p,rfl⟩
      have hp : (capBranchedProjection x d n (capBranchInclusion x d n p)).val =
          (trueCapInterior x d b).val.val := hc.trans (actualInteriorPosting x d b).symm
      rw [hp] at hd
      exact False.elim ((trueCapInterior x d b).property hd)

def outgoingRegularSeamEquiv : OutgoingRegularInteriorPullback x d n ≃ OutgoingRegularSeam x d n :=
  Equiv.ofBijective (outgoingRegularIntoSeam x d n) (outgoingRegularIntoSeam_bijective x d n)

theorem outgoingRegularSeamEquiv_symm_continuous : Continuous (outgoingRegularSeamEquiv x d n).symm := by
  let e := outgoingRegularSeamEquiv x d n
  have hb : (fun z : OutgoingRegularSeam x d n => ((e.symm z).val.1.1.val, (e.symm z).val.1.2)) =
      (fun z => z.val.val.1) := by
    funext z
    exact congrArg (fun z : OutgoingRegularSeam x d n => z.val.val.1) (e.apply_symm_apply z)
  have hc : (fun z : OutgoingRegularSeam x d n => capCoverInclusion x d n (e.symm z).val.2) =
      (fun z => z.val.val.2) := by
    funext z
    exact congrArg (fun z : OutgoingRegularSeam x d n => z.val.val.2) (e.apply_symm_apply z)
  have cb : Continuous (fun z : OutgoingRegularSeam x d n => (e.symm z).val.1) := by
    have cv : Continuous (fun z : OutgoingRegularSeam x d n =>
        ((e.symm z).val.1.1.val, (e.symm z).val.1.2)) := by
      rw [hb]
      fun_prop
    exact ((cv.fst.subtype_mk _).prodMk cv.snd)
  have cc : Continuous (fun z : OutgoingRegularSeam x d n => (e.symm z).val.2) := by
    apply (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun z : OutgoingRegularSeam x d n => capCoverInclusion x d n (e.symm z).val.2)
    rw [hc]
    fun_prop
  exact (cb.prodMk cc).subtype_mk _

def outgoingRegularSeamHomeomorph : OutgoingRegularInteriorPullback x d n ≃ₜ OutgoingRegularSeam x d n where
  toEquiv := outgoingRegularSeamEquiv x d n
  continuous_toFun := by
    have hc := (capCoverInclusion_continuous x d n).comp
      (continuous_snd.comp continuous_subtype_val : Continuous (fun z : OutgoingRegularInteriorPullback x d n => z.val.2))
    exact (((by fun_prop : Continuous (fun z : OutgoingRegularInteriorPullback x d n =>
      (z.val.1.1.val, z.val.1.2))).prodMk hc).subtype_mk _).subtype_mk _
  continuous_invFun := outgoingRegularSeamEquiv_symm_continuous x d n

def outgoingRegularBoundaryProduct :
    GG22.ActualBoundaryCover x d n × capAttachmentTimeOpen x d ≃ₜ OutgoingRegularSeam x d n :=
  ((outgoingRegularInitialReorder x d n).trans (outgoingRegularTransport x d n)).trans
    (outgoingRegularSeamHomeomorph x d n)

@[simp] theorem outgoingRegularBoundaryProduct_parameter
    (z : GG22.ActualBoundaryCover x d n × capAttachmentTimeOpen x d) :
    (outgoingRegularBoundaryProduct x d n z).val.val.1 = (z.1.val.2.val, z.2) := rfl

@[simp] theorem outgoingRegularBoundaryProduct_raw_time
    (z : GG22.ActualBoundaryCover x d n × capAttachmentTimeOpen x d) :
    2 + (outgoingRegularBoundaryProduct x d n z).val.val.1.2.val = 2 + z.2.val := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
