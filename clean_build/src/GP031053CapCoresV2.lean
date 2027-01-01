import GP031053Truncation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open Geometry.GP01 Metric _root_.Topology
open SourceActualCapSphereCollar SourceActualCapPairCollar
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def outgoingOuterCollar (δ : ℝ) : Set V4 :=
  (capSphereCollar x d).target ∩ {y | ballDefiner y < δ}

def outgoingCappedCore (δ : ℝ) : Set V4 :=
  closedBall 0 1 \ outgoingOuterCollar x d δ

theorem outgoingOuterCollar_open (δ : ℝ) : IsOpen (outgoingOuterCollar x d δ) :=
  (capSphereCollar x d).open_target.inter (isOpen_lt ballDefiner_contDiff.continuous continuous_const)

theorem outgoingCappedCore_compact (δ : ℝ) : IsCompact (outgoingCappedCore x d δ) :=
  IsCompact.diff (isCompact_closedBall (x := (0 : V4)) (r := 1)) (outgoingOuterCollar_open x d δ)

theorem outgoingCappedCore_sub_ball (δ : ℝ) (hδ : 0 < δ) :
    outgoingCappedCore x d δ ⊆ (capAttachmentBall x d : Set V4) := by
  intro y hy
  change y ∈ ball (0 : V4) 1
  rw [mem_ball,dist_zero_right]
  have hle : ‖y‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hy.1
  by_contra hn
  have he : ‖y‖ = 1 := le_antisymm hle (le_of_not_gt hn)
  apply hy.2
  have hs : y ∈ sphere (0 : V4) 1 := by simpa only [mem_sphere,dist_zero_right] using he
  refine ⟨capSphereCollar_sphere_subset_target x d hs,?_⟩
  change ballDefiner y < δ
  rw [ballDefiner,real_inner_self_eq_norm_sq,he]
  norm_num
  exact hδ

theorem outgoingBall_compact_or_collar (δ : ℝ) (hδ : δ < capAttachmentWidth x d)
    (q : capAttachmentBall x d) :
    q.val ∈ outgoingCappedCore x d δ ∨ ∃ p : UnitS3 × capAttachmentTimeOpen x d,
      p.2.val < δ ∧ capAttachmentCapPoint x d p = q := by
  classical
  by_cases h : q.val ∈ outgoingOuterCollar x d δ
  · right
    have hn : ‖q.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using (show q.val ∈ ball (0 : V4) 1 from q.property)
    have hpos : 0 < ballDefiner q.val := by
      rw [ballDefiner,real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg q.val]
    let y : capInteriorCollarOpen x d := ⟨q.val,h.1,hpos⟩
    let z := (capInteriorCollarDiffeomorph x d).symm y
    have ht : z.val.2 = ballDefiner q.val := capInteriorCollar_time x d y
    have hz : z.val.2 < δ := ht.trans_lt h.2
    let p : UnitS3 × capAttachmentTimeOpen x d := (z.val.1,⟨z.val.2,z.property.1,hz.trans hδ⟩)
    refine ⟨p,hz,Subtype.ext ?_⟩
    have he : capAttachmentParameter x d p = z := Subtype.ext rfl
    change (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p)).val = q.val
    rw [he]
    exact congrArg (fun a : capInteriorCollarOpen x d => a.val)
      ((capInteriorCollarDiffeomorph x d).apply_symm_apply y)
  · left
    exact ⟨ball_subset_closedBall q.property,h⟩


def incomingCappedCore : Set V4 := closedBall 0 (3/4)

theorem incomingCappedCore_compact : IsCompact incomingCappedCore := isCompact_closedBall _ _

theorem incomingCappedCore_sub_ball : incomingCappedCore ⊆ (incomingCapBall : Set V4) := by
  intro y hy
  change y ∈ closedBall (0 : V4) (3/4) at hy
  change y ∈ ball (0 : V4) 1
  rw [mem_closedBall,dist_zero_right] at hy
  rw [mem_ball,dist_zero_right]
  linarith

theorem incomingBall_compact_or_collar (q : incomingCapBall) :
    q.val ∈ incomingCappedCore ∨ ∃ p : UnitS3 × capAttachmentTimeOpen x d,
      p.2.val < capAttachmentWidth x d / 2 ∧ incomingAttachmentCapPoint x d p = q := by
  classical
  by_cases h : q.val ∈ incomingCappedCore
  · exact Or.inl h
  · right
    change q.val ∉ closedBall (0 : V4) (3/4) at h
    rw [mem_closedBall,dist_zero_right,not_le] at h
    have hn : ‖q.val‖ < 1 := by simpa only [mem_ball,dist_zero_right]
          using (show q.val ∈ ball (0 : V4) 1 from q.property)
    let y : incomingAnnulus := ⟨q.val,by
      change dist q.val (0 : V4) ∈ Ioo (1/2 : ℝ) 1
      rw [dist_zero_right]
      exact ⟨by linarith,hn⟩⟩
    let b := capAttachmentWidth x d
    have hb : 0 < b := capAttachmentWidth_pos x d
    let J := incomingCollarHomeomorph b hb
    let p := J.symm y
    have ht : p.2.val = 2*b*(1 - ‖q.val‖) := (GP031042RadialV2.incomingOrdinary_inverse_values b hb y).2
    refine ⟨p,?_,Subtype.ext ?_⟩
    · rw [ht]
      have hmul := mul_lt_mul_of_pos_left h hb
      change 2*b*(1 - ‖q.val‖) < b/2
      nlinarith
    · exact congrArg (fun t : incomingAnnulus => t.val) (J.apply_symm_apply y)

#print axioms incomingCappedCore_compact
#print axioms incomingBall_compact_or_collar
#print axioms outgoingCappedCore_compact
#print axioms outgoingCappedCore_sub_ball
#print axioms outgoingBall_compact_or_collar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
