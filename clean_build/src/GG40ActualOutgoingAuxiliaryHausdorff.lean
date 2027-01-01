import GG40ActualOutgoingAuxiliaryCarrier
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCollarIdentification SourceTruncatedCollarGluing SourceOpenCollarGluing
open SeifertRadialPushIn (ballDefiner)
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The same actual original cap flow across the closed attachment time
interval, paired with the exact negative outgoing product time. -/
def actualOutgoingAuxiliaryClosedPair
    (p : UnitS3 × Icc (0 : ℝ) (capAttachmentWidth x d)) :
    E4 × (UnitS3 × ℝ) :=
  (capSphereTimeMap x d (p.1,p.2.val),(p.1,-p.2.val))

theorem actualOutgoingAuxiliaryClosedPair_continuous :
    Continuous (actualOutgoingAuxiliaryClosedPair x d) := by
  have ht : Continuous (fun p : UnitS3 × Icc (0 : ℝ) (capAttachmentWidth x d) => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact ((capSphereTimeMap_contMDiff x d).continuous.comp
    (continuous_fst.prodMk ht)).prodMk (continuous_fst.prodMk ht.neg)

def outgoingAuxiliaryForget
    (z : capAttachmentBall x d × OriginalOutgoingExtendedProduct x d) :
    E4 × (UnitS3 × ℝ) :=
  (z.1.val,(z.2.1,z.2.2.val))

theorem outgoingAuxiliaryForget_continuous :
    Continuous (outgoingAuxiliaryForget x d) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

theorem outgoingAuxiliary_crossGraph_exact :
    crossGraph (outgoingAuxiliaryOverlap x d) =
      (outgoingAuxiliaryForget x d) ⁻¹' range (actualOutgoingAuxiliaryClosedPair x d) := by
  ext z
  constructor
  · rintro ⟨hx,hxy⟩
    rw [outgoingAuxiliaryOverlap_source] at hx
    obtain ⟨p,hp⟩ := hx
    have hy : outgoingProductLeg x d p = z.2 := by
      rw [← outgoingAuxiliaryOverlap_apply x d p,hp]
      exact hxy
    refine ⟨(p.1,⟨p.2.val,p.2.property.1.le,p.2.property.2.le⟩),?_⟩
    exact Prod.ext (congrArg Subtype.val hp)
      (congrArg (fun q : OriginalOutgoingExtendedProduct x d => (q.1,q.2.val)) hy)
  · rintro ⟨p,hp⟩
    have hx : (actualOutgoingAuxiliaryClosedPair x d p).1 = z.1.val :=
      congrArg Prod.fst hp
    have hy : (p.1,-p.2.val) = (z.2.1,z.2.2.val) :=
      congrArg Prod.snd hp
    have hfull : (p.1,p.2.val) ∈ capSphereTimeDomain x d := by
      have hpos := (actualCapSphereFlowData x d).width_pos
      exact ⟨by have h := p.2.property.1; change -capFlowWidth x d < p.2.val; linarith,
        p.2.property.2.trans_lt (capAttachmentWidth_lt x d)⟩
    have ht := capSphereTimeMap_time x d (p.1,p.2.val) hfull
    have hlower : 0 < p.2.val := by
      have hz := z.1.property
      change z.1.val ∈ ball (0 : E4) 1 at hz
      rw [mem_ball_zero_iff] at hz
      change capSphereTimeMap x d (p.1,p.2.val)=z.1.val at hx
      rw [hx,ballDefiner,real_inner_self_eq_norm_sq] at ht
      have hn := norm_nonneg z.1.val
      nlinarith
    have hupper : p.2.val < capAttachmentWidth x d := by
      have hz := z.2.2.property
      change -capAttachmentWidth x d < z.2.2.val at hz
      have hytime : -p.2.val = z.2.2.val := congrArg Prod.snd hy
      rw [← hytime] at hz
      linarith
    let q : OriginalOutgoingCollarParam x d := (p.1,⟨p.2.val,hlower,hupper⟩)
    have hq : capAttachmentCapPoint x d q = z.1 := Subtype.ext hx
    have hbound : p.1 = z.2.1 := congrArg (fun a : UnitS3 × ℝ => a.1) hy
    have htime : -p.2.val = z.2.2.val := congrArg (fun a : UnitS3 × ℝ => a.2) hy
    have hr : outgoingProductLeg x d q = z.2 := by
      apply Prod.ext
      · exact hbound
      · apply Subtype.ext
        exact htime
    refine ⟨?_,?_⟩
    · rw [outgoingAuxiliaryOverlap_source]
      exact ⟨q,hq⟩
    · rw [← hq,outgoingAuxiliaryOverlap_apply]
      exact hr

theorem outgoingAuxiliary_crossGraph_isClosed :
    IsClosed (crossGraph (outgoingAuxiliaryOverlap x d)) := by
  rw [outgoingAuxiliary_crossGraph_exact]
  exact (isCompact_range (actualOutgoingAuxiliaryClosedPair_continuous x d)).isClosed.preimage
    (outgoingAuxiliaryForget_continuous x d)

theorem outgoingAuxiliary_hausdorff : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  gluedCollar_t2Space_of_closedCrossGraph _
    (outgoingAuxiliary_crossGraph_isClosed x d)

theorem outgoingAuxiliary_secondCountable :
    SecondCountableTopology (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  inferInstance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryClosedPair
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryClosedPair_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliaryForget
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliaryForget_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliary_crossGraph_exact
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliary_crossGraph_isClosed
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliary_hausdorff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliary_secondCountable
