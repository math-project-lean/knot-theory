import CT01OriginalSigmaEulerCurrentCover
import CT01CurrentLiteralSourceCircleHomeomorph
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory DifferentialGeometry.Topology
open scoped ContDiff Manifold InnerProductSpace
open _root_.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.SameAmbientClockSourceRetraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open OriginalEulerCover GP031045V2 GP031046 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d


local notation "J" => Set.Icc (0:ℝ) 1

def sourceCircleSliceRetraction {U : Type} [TopologicalSpace U]
    (e : (Circle × T) ≃ₜ U) (t : T) : Prop :=
    let i := fun k : Circle => e (k,t)
    let r := fun u : U => (e.symm u).1
    (Continuous i ∧ Continuous r ∧ Function.LeftInverse r i) ∧
      ∃ H : C(J × U,U),
        (∀ u, H (⟨0,by simp⟩,u) = u) ∧
        (∀ u, H (⟨1,by simp⟩,u) = i (r u)) ∧
        (∀ a k,H (a,i k) = i k) ∧ (∀ a u,r (H (a,u)) = r u)

/-- The actual source collar retraction fixes the physical
angular coordinate throughout. This is used on both distinct seam overlaps. -/
theorem actual_source_circle_slice_retraction {U : Type} [TopologicalSpace U]
    (e : (Circle × T) ≃ₜ U) (t : T) : sourceCircleSliceRetraction x d e t := by
  let i := fun k : Circle => e (k,t)
  let r := fun u : U => (e.symm u).1
  have ci : Continuous i := e.continuous.comp (continuous_id.prodMk continuous_const)
  have cr : Continuous r := continuous_fst.comp e.symm.continuous
  have lr : Function.LeftInverse r i := fun k => congrArg Prod.fst (e.symm_apply_apply (k,t))
  refine ⟨⟨ci,cr,lr⟩,?_⟩
  let v := fun s : J × U => (1-s.1.val) * (e.symm s.2).2.val + s.1.val * t.val
  have vt (s : J × U) : v s ∈ (T : Set ℝ) := by
    have cv : Convex ℝ (T : Set ℝ) := convex_Ioo _ _
    exact cv (e.symm s.2).2.property t.property (by linarith [s.1.property.2]) s.1.property.1 (by ring)
  have c₁ : Continuous (fun s : J × U => s.1.val) := continuous_subtype_val.comp continuous_fst
  have c₂ : Continuous (fun s : J × U => (e.symm s.2).2.val) :=
    (continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)).comp continuous_snd
  have cv : Continuous v := ((continuous_const.sub c₁).mul c₂).add (c₁.mul continuous_const)
  let h : C(J × U,U) := ⟨fun s => e (r s.2,⟨v s,vt s⟩),
    e.continuous.comp ((cr.comp continuous_snd).prodMk (cv.subtype_mk _))⟩
  refine ⟨h,?_,?_,?_,?_⟩
  · intro u
    change e (r u,⟨(1-0) * (e.symm u).2.val + 0 * t.val,_⟩) = u
    have E : (r u,⟨(1-0) * (e.symm u).2.val + 0 * t.val,vt (⟨0,by simp⟩,u)⟩) = e.symm u :=
      Prod.ext rfl (Subtype.ext (by simp))
    rw [E,e.apply_symm_apply]
  · intro u
    change e (r u,⟨(1-1) * (e.symm u).2.val + 1 * t.val,_⟩) = e (r u,t)
    congr 1
    exact Prod.ext rfl (Subtype.ext (by simp))
  · intro a k
    change e (r (i k),⟨(1-a.val) * (e.symm (i k)).2.val + a.val * t.val,_⟩) = i k
    congr 1
    apply Prod.ext (lr k)
    apply Subtype.ext
    have E : e.symm (i k) = (k,t) := e.symm_apply_apply _
    simp only [E]
    ring
  · intro a u
    change (e.symm (e (r u,⟨v (a,u),vt (a,u)⟩))).1 = r u
    rw [e.symm_apply_apply]


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralSourceCircleHomeomorph

/-- Both open source overlap arms strongly retract to the literal posted
circles at the supplied ambient cut, without choosing a second time. The
cap labels here are the actual original representative and unknot maps. -/
theorem actual_CT01_source_overlap_retracts_at_same_ambient_cut (t : T) :
    let Ei := actual_CT01_incoming_sigma_intersection x d G
    let Eo := actual_CT01_outgoing_sigma_intersection x d G
    sourceCircleSliceRetraction x d Ei t ∧ sourceCircleSliceRetraction x d Eo t ∧
    (∀ θ : Circle, (Ei (θ,t)).val.val =
      leftInclusion (actualTwoCapOverlap x d G)
        (Sum.inr (incomingAttachmentCapPoint x d (unknotRepresentative θ,t)))) ∧
    (∀ θ : Circle, (Eo (θ,t)).val.val =
      leftInclusion (actualTwoCapOverlap x d G)
        (Sum.inl (capAttachmentCapPoint x d (d.representative θ,t)))) := by
  intro Ei Eo
  refine ⟨actual_source_circle_slice_retraction x d Ei t,
    actual_source_circle_slice_retraction x d Eo t,?_,?_⟩
  · intro θ
    have h := congrArg Subtype.val
      (actual_CT01_incoming_sigma_intersection_read x d G (θ,t))
    change (Ei (θ,t)).val.val =
      leftInclusion (actualTwoCapOverlap x d G)
        (Sum.inr (incomingDiskToBall (incomingDiskSeamPt x d (θ,t)))) at h
    rw [incomingDiskSeam_raw] at h
    exact h
  · intro θ
    change leftInclusion (actualTwoCapOverlap x d G)
      (Sum.inl (pushedOutgoing x d (physicalOutgoingOverlapParam x d G (θ,t)).val).val) = _
    rw [physicalOutgoingOverlapParam_point]

/-- The images of the two strong-retraction sections are not merely
homeomorphic to circles. They are the same original compact seam points,
in the original incoming/outgoing order. -/
theorem actual_CT01_source_overlap_sections_are_compact_seam (t : T) :
    (∀ θ : Circle, (actual_CT01_incoming_sigma_intersection x d G (θ,t)).val =
      (ct01_current_literal_source_circle_homeomorph x d G t (Sum.inl θ)).val) ∧
    (∀ θ : Circle, (actual_CT01_outgoing_sigma_intersection x d G (θ,t)).val =
      (ct01_current_literal_source_circle_homeomorph x d G t (Sum.inr θ)).val) := by
  obtain ⟨_,_,hi,ho⟩ := actual_CT01_source_overlap_retracts_at_same_ambient_cut x d G t
  constructor
  · intro θ
    apply Subtype.ext
    rw [ct01_current_literal_source_circle_homeomorph_readback]
    exact hi θ
  · intro θ
    apply Subtype.ext
    rw [ct01_current_literal_source_circle_homeomorph_readback]
    exact ho θ

#print axioms actual_CT01_source_overlap_retracts_at_same_ambient_cut
#print axioms actual_CT01_source_overlap_sections_are_compact_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.SameAmbientClockSourceRetraction
