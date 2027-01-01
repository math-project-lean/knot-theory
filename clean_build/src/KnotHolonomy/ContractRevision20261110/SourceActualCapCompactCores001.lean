import KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
import KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

/-! Actual compact cores of the two open cap balls. The outgoing core is
the closed unit ball minus a narrow neighborhood supplied by the SAME cap
flow. The incoming core is the radius-three-quarters closed ball. Every
point outside either compact core lies in the corresponding actual collar
at time less than half the common attachment width. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261110.SourceActualCapCompactCores001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSphereCoordinates SourceActualCapSphereCollar
open SourceActualCapInteriorCollar
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def outgoingNarrowCollarNeighborhood : Set E4 :=
  (capSphereCollar x d).target ∩ {y | ballDefiner y < capAttachmentWidth x d/2}

theorem outgoingNarrowCollarNeighborhood_isOpen :
    IsOpen (outgoingNarrowCollarNeighborhood x d) :=
  (capSphereCollar x d).open_target.inter
    (isOpen_Iio.preimage ballDefiner_contDiff.continuous)

theorem outgoingNarrowCollarNeighborhood_sphere :
    sphere (0 : E4) 1 ⊆ outgoingNarrowCollarNeighborhood x d := by
  intro y hy
  refine ⟨capSphereCollar_sphere_subset_target x d hy,?_⟩
  have hn := mem_sphere_zero_iff_norm.mp hy
  change ballDefiner y < capAttachmentWidth x d/2
  rw [ballDefiner,real_inner_self_eq_norm_sq,hn]
  have hb := capAttachmentWidth_pos x d
  norm_num
  linarith

def outgoingCapCoreCarrier : Set E4 :=
  closedBall (0 : E4) 1 \ outgoingNarrowCollarNeighborhood x d

theorem outgoingCapCoreCarrier_isCompact : IsCompact (outgoingCapCoreCarrier x d) :=
  (isCompact_closedBall (0 : E4) 1).diff (outgoingNarrowCollarNeighborhood_isOpen x d)

theorem outgoingCapCoreCarrier_inside : outgoingCapCoreCarrier x d ⊆ capAttachmentBall x d := by
  intro y hy
  change y ∈ ball (0 : E4) 1
  rw [mem_ball_zero_iff]
  have hc : ‖y‖≤1 := mem_closedBall_zero_iff.mp hy.1
  by_contra h
  have hn : ‖y‖=1 := le_antisymm hc (not_lt.mp h)
  exact hy.2 (outgoingNarrowCollarNeighborhood_sphere x d (mem_sphere_zero_iff_norm.mpr hn))

def outgoingCapCorePoint (y : outgoingCapCoreCarrier x d) : capAttachmentBall x d :=
  ⟨y.val,outgoingCapCoreCarrier_inside x d y.property⟩

theorem outgoingCapCorePoint_continuous : Continuous (outgoingCapCorePoint x d) :=
  continuous_subtype_val.subtype_mk _

theorem outgoingCapCorePoint_isCompact_range : IsCompact (range (outgoingCapCorePoint x d)) := by
  letI : CompactSpace (outgoingCapCoreCarrier x d) :=
    isCompact_iff_compactSpace.mp (outgoingCapCoreCarrier_isCompact x d)
  exact isCompact_range (outgoingCapCorePoint_continuous x d)

theorem outgoingCapCore_or_short_collar (y : capAttachmentBall x d) :
    y ∈ range (outgoingCapCorePoint x d) ∨
      ∃ p : UnitS3 × capAttachmentTimeOpen x d,
        capAttachmentCapPoint x d p=y ∧ p.2.val<capAttachmentWidth x d/2 := by
  classical
  by_cases hy : y.val ∈ outgoingCapCoreCarrier x d
  · exact Or.inl ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩
  · have hN : y.val ∈ outgoingNarrowCollarNeighborhood x d := by
      by_contra hN
      exact hy ⟨ball_subset_closedBall y.property,hN⟩
    let v := (capSphereCollar x d).symm y.val
    have ht : v.2=ballDefiner y.val := capSphereCollar_inverse_time x d y.val hN.1
    have hpos : 0<v.2 := by
      rw [ht,ballDefiner,real_inner_self_eq_norm_sq]
      have hn : ‖y.val‖<1 := mem_ball_zero_iff.mp y.property
      have hn0 := norm_nonneg y.val
      nlinarith
    have hhalf : v.2<capAttachmentWidth x d/2 := ht.symm ▸ hN.2
    have hlt : v.2<capAttachmentWidth x d := by
      have hb := capAttachmentWidth_pos x d
      linarith
    let p : UnitS3 × capAttachmentTimeOpen x d := (v.1,⟨v.2,hpos,hlt⟩)
    refine Or.inr ⟨p,?_,hhalf⟩
    apply Subtype.ext
    change capSphereTimeMap x d v=y.val
    exact (capSphereCollar x d).right_inv hN.1

def incomingCapCoreCarrier : Set E4 := closedBall (0 : E4) (3/4)

theorem incomingCapCoreCarrier_inside : incomingCapCoreCarrier ⊆ incomingCapBall := by
  intro y hy
  change y ∈ ball (0 : E4) 1
  rw [mem_ball_zero_iff]
  have h : ‖y‖≤(3/4 : ℝ) := mem_closedBall_zero_iff.mp hy
  linarith

def incomingCapCorePoint (y : incomingCapCoreCarrier) : incomingCapBall :=
  ⟨y.val,incomingCapCoreCarrier_inside y.property⟩

theorem incomingCapCorePoint_continuous : Continuous incomingCapCorePoint :=
  continuous_subtype_val.subtype_mk _

theorem incomingCapCorePoint_isCompact_range : IsCompact (range incomingCapCorePoint) := by
  letI : CompactSpace incomingCapCoreCarrier :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) (3/4))
  exact isCompact_range incomingCapCorePoint_continuous

theorem incomingCapCore_or_short_collar (b : ℝ) (hb : 0<b) (y : incomingCapBall) :
    y ∈ range incomingCapCorePoint ∨
      ∃ p : UnitS3 × incomingTimeOpen b,
        incomingCapPoint b hb p=y ∧ p.2.val<b/2 := by
  classical
  by_cases hy : y.val ∈ incomingCapCoreCarrier
  · exact Or.inl ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩
  · have hn : (3/4 : ℝ)<‖y.val‖ := by
      apply lt_of_not_ge
      intro h
      exact hy (mem_closedBall_zero_iff.mpr h)
    have hN : y.val ∈ incomingAnnulus := by
      change dist y.val 0 ∈ Ioo (1/2 : ℝ) 1
      rw [dist_zero_right]
      exact ⟨by linarith,mem_ball_zero_iff.mp y.property⟩
    let p := (incomingCollarHomeomorph b hb).symm ⟨y.val,hN⟩
    refine Or.inr ⟨p,?_,?_⟩
    · apply Subtype.ext
      exact congrArg (fun z : incomingAnnulus => z.val)
        ((incomingCollarHomeomorph b hb).apply_symm_apply ⟨y.val,hN⟩)
    · change 2*b*(1-dist y.val 0)<b/2
      rw [dist_zero_right]
      nlinarith

#print axioms outgoingCapCore_or_short_collar
#print axioms incomingCapCore_or_short_collar
end KnotHolonomy.ContractRevision20261110.SourceActualCapCompactCores001
