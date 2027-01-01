import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01OutgoingSourceCollar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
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
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryParameter SourceActualCapBoundaryTube

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

local notation "I2" => 𝓡 2

local notation "T" => capAttachmentTimeOpen x d
local notation "J" => Icc (0:ℝ) 1
local notation "F" => (sourceCapSurface x).core.carrier

/-- The literal ball-trimmed outgoing carrier is exactly the real
intrinsic interior of the SAME Seifert surface. -/
theorem actual_outgoing_trim_iff_intrinsic_interior (p : F) :
    p ∈ outgoingParameterOpen x d ↔ boundaryModel.IsInteriorPoint p := by
  constructor
  · intro h
    exact outgoingParameter_interior x d (⟨p,h⟩ : outgoingParameterOpen x d)
  · intro h
    change (sourceCap x d).map p ∈ Metric.ball (0 : V4) 1
    rw [Metric.mem_ball,dist_zero_right]
    apply lt_of_le_of_ne ((sourceCap x d).norm_le_one p)
    intro eq
    exact ((boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mp h)
      (((sourceCap x d).norm_eq_one_iff p).mp eq)

/-- The actual outgoing overlap has a physical angular slice homotopic,
in the SAME full Seifert carrier, to its original final boundary with
the original boundary parameter map. The homotopy does not assign a sign
to that parameter map or assert that the final boundary has been filled. -/
theorem actual_outgoing_slice_matches_original_Seifert_boundary :
    ∃ t : T, ∃ h : C(J × Circle,F),
      (∀ θ, h (⟨0,by simp⟩,θ) = sourceCapBoundaryMap x d θ) ∧
      (∀ θ, h (⟨1,by simp⟩,θ) =
        ((actual_CT01_outgoing_source_collar x d G) (θ,t)).val.val) := by
  let r := min (capAttachmentWidth x d) (capCollarWidth x d) / 2
  have rpos : 0 < r :=
    div_pos (lt_min (capAttachmentWidth_pos x d) (capCollarWidth_pos x d)) (by norm_num)
  have rA : r < capAttachmentWidth x d := by
    unfold r
    linarith [min_le_left (capAttachmentWidth x d) (capCollarWidth x d),capAttachmentWidth_pos x d]
  have rF : r ≤ capCollarWidth x d := by
    unfold r
    linarith [min_le_right (capAttachmentWidth x d) (capCollarWidth x d),capCollarWidth_pos x d]
  let t : T := ⟨r,⟨rpos,rA⟩⟩
  let v : J → CapCollarTime x d := fun u =>
    ⟨u.val * r,⟨mul_nonneg u.property.1 rpos.le, (mul_le_mul_of_nonneg_right u.property.2 rpos.le).trans (by simpa using rF)⟩⟩
  have cv : Continuous v := (continuous_subtype_val.mul continuous_const).subtype_mk _
  let h : C(J × Circle,F) := ⟨fun p => capCollarParameter x d (p.2,v p.1),
    (capCollarParameter_smooth x d).continuous.comp (continuous_snd.prodMk (cv.comp continuous_fst))⟩
  refine ⟨t,h,?_,?_⟩
  · intro θ
    have ev : v ⟨0,by simp⟩ = ⟨0,⟨le_rfl,(capCollarWidth_pos x d).le⟩⟩ :=
      Subtype.ext (zero_mul r)
    change capCollarParameter x d (θ,v ⟨0,by simp⟩) = _
    rw [ev,capCollarParameter_zero]
  · intro θ
    rw [actual_CT01_outgoing_source_collar_read]
    apply (sourceCap x d).map.isEmbedding.injective
    have ev : v ⟨1,by simp⟩ = ⟨r,⟨rpos.le,rF⟩⟩ := Subtype.ext (one_mul r)
    change (sourceCap x d).map (capCollarParameter x d (θ,v ⟨1,by simp⟩)) =
      (pushedOutgoing x d (physicalOutgoingOverlapParam x d G (θ,t)).val).val.val
    rw [ev]
    have l := capCollarParameter_value x d (θ,⟨r,⟨rpos.le,rF⟩⟩)
    change _ = (capBoundaryTube x d) ((θ,0),r) at l
    rw [l,capBoundaryTube_axis_value]
    rw [physicalOutgoingOverlapParam_point]
    rfl
#print axioms actual_outgoing_trim_iff_intrinsic_interior
#print axioms actual_outgoing_slice_matches_original_Seifert_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
