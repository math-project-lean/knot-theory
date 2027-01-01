import CT01CurrentAmbientOverlapSDRInclusionSquaresV5
import CT01CurrentAmbientOverlapAffineSDRV4
import CT01CurrentOutwardSignedGeometryAtOneWitness
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01AmbientSmallSignedClock
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open SourceActualCapSphereCollar
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open CT01CurrentOutwardFirstAmbientSigns
open scoped ContDiff Manifold InnerProductSpace
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralAmbientOverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapProjectionV4
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapInclusionsV4
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientCapsOpenSDRV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientRetainedOpenSDR
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapSDRInclusionSquaresV5
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutwardSignedGeometryAtOneWitness
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Ov" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G


local notation "Clock" => capAttachmentTimeOpen x d
local notation "S" => (UnitS3 ⊕ UnitS3)
local notation "CoreMeet" => (fun t : T => (range (ct01CompactBothCapsInsertion x d G t) ∩
  range (ct01CompactRetainedInsertion x d G t)))


local notation "Caps" => ambientCapsOpen x d G
local notation "Ret" => ambientRetainedOpen x d G



open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapAffineSDRV4

theorem actualOutgoingCappedCore_is_closedBall_below (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < capAttachmentWidth x d / 2 ∧ δ < 1 ∧ δ < ε ∧
      outgoingCappedCore x d δ = closedBall (0:E4) (Real.sqrt (1-δ)) := by
  let T := (capSphereCollar x d).target
  let B : Set E4 := closedBall 0 1
  let bad := B \ T
  have K : IsCompact bad := IsCompact.diff (isCompact_closedBall (x := (0:E4)) (r := 1)) (capSphereCollar x d).open_target
  have positive (y : E4) (h : y ∈ bad) : 0 < ballDefiner y := by
    have le : ‖y‖ ≤ 1 := by simpa only [B,mem_closedBall,dist_zero_right] using (show y ∈ B from h.1)
    have ne : ‖y‖ ≠ 1 := by
      intro e
      have hs : y ∈ sphere (0:E4) 1 := by simpa only [mem_sphere,dist_zero_right] using e
      exact h.2 (capSphereCollar_sphere_subset_target x d hs)
    rw [ballDefiner,real_inner_self_eq_norm_sq]
    nlinarith [lt_of_le_of_ne le ne,norm_nonneg y]
  have bound : ∃ e : ℝ, 0 < e ∧ ∀ y ∈ bad, e ≤ ballDefiner y := by
    by_cases h : bad.Nonempty
    · obtain ⟨z,hz,least⟩ := K.exists_isMinOn h ballDefiner_contDiff.continuous.continuousOn
      exact ⟨_,positive z hz,fun y hy => least hy⟩
    · exact ⟨1,by norm_num,fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨e,ep,eb⟩ := bound
  let δ := min (min (min (capAttachmentWidth x d / 4) (1/2)) e) (ε/2)
  have dp : 0 < δ := by
    unfold δ
    exact lt_min (lt_min (lt_min (by linarith [capAttachmentWidth_pos x d]) (by norm_num)) ep)
      (by linarith)
  have dOld : δ ≤ min (min (capAttachmentWidth x d / 4) (1/2)) e := min_le_left _ _
  have dWidth : δ ≤ capAttachmentWidth x d / 4 :=
    dOld.trans ((min_le_left _ _).trans (min_le_left _ _))
  have dHalf : δ ≤ (1/2 : ℝ) := dOld.trans ((min_le_left _ _).trans (min_le_right _ _))
  have dw : δ < capAttachmentWidth x d / 2 := by linarith [capAttachmentWidth_pos x d]
  have d1 : δ < 1 := by linarith
  have de : δ ≤ e := dOld.trans (min_le_right _ _)
  have dε : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨δ,dp,dw,d1,dε,?_⟩
  ext y
  have q : (Real.sqrt (1-δ))^2 = 1-δ := Real.sq_sqrt (by linarith)
  have rs : 0 ≤ Real.sqrt (1-δ) := Real.sqrt_nonneg _
  change (y ∈ B ∧ ¬ (y ∈ T ∧ ballDefiner y < δ)) ↔ y ∈ closedBall (0:E4) _
  have hm : y ∈ closedBall (0:E4) (Real.sqrt (1-δ)) ↔ ‖y‖ ≤ Real.sqrt (1-δ) := by
    simp only [mem_closedBall,dist_zero_right]
  rw [hm]
  constructor
  · intro h
    have bn : δ ≤ ballDefiner y := by
      by_contra! hy
      have t : y ∈ T := by
        by_contra hT
        exact (not_lt_of_ge (de.trans (eb y ⟨h.1,hT⟩))) hy
      exact h.2 ⟨t,hy⟩
    rw [ballDefiner,real_inner_self_eq_norm_sq] at bn
    by_contra! hY
    nlinarith [norm_nonneg y]
  · intro h
    have nn : 0 ≤ ‖y‖ := norm_nonneg y
    have sq : ‖y‖^2 ≤ 1-δ := by nlinarith
    have yn : ‖y‖ ≤ 1 := by
      by_contra! hf
      nlinarith
    refine ⟨by simpa only [B,mem_closedBall,dist_zero_right] using yn,?_⟩
    rintro ⟨_,hy⟩
    rw [ballDefiner,real_inner_self_eq_norm_sq] at hy
    linarith


private theorem ct01_exact_clipped_ball (r : ℝ) (rp : 0 < r) (rw : r < 1) :
    CT01ExactBallRetracts (closedBall (0:E4) r)
      (fun _ hp => mem_ball.mpr ((mem_closedBall.mp hp).trans_lt rw)) := by
  obtain ⟨H,a,b,c,d⟩ := ct01_native_ball_strong_retraction (V:=E4) r rp rw
  exact ⟨ct01BallCoreRetraction r rp,H,a,b,c,d⟩

private theorem ct01_exact_ball_transport (K : Set E4) (r : ℝ)
    (rp : 0 < r) (rw : r < 1) (eq : K = closedBall (0:E4) r) :
    ∀ h : K ⊆ ball (0:E4) 1, CT01ExactBallRetracts K h := by
  subst K
  intro h
  exact ct01_exact_clipped_ball r rp rw

private theorem ct01_exact_outgoing_ball_clause (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (δ : ℝ) (dp : 0 < δ) (d1 : δ < 1)
    (eq : outgoingCappedCore x d δ = closedBall (0:E4) (Real.sqrt (1-δ))) :
    CT01ExactBallRetracts (outgoingCappedCore x d δ) (outgoingCappedCore_sub_ball x d δ dp) := by
  refine ct01_exact_ball_transport _ _ (Real.sqrt_pos.2 (by linarith)) ?_ eq
    (outgoingCappedCore_sub_ball x d δ dp)
  have h := Real.sq_sqrt (show 0 ≤ 1-δ by linarith)
  nlinarith [Real.sqrt_nonneg (1-δ)]

def StrongCore {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A,B)) : Prop :=
  ∃ (r : C(B,A)) (H : C(unitInterval × B,B)), Function.LeftInverse r i ∧
    (∀ p,H (0,p) = p) ∧ (∀ p,H (1,p) = i (r p)) ∧ (∀ u p,H (u,i p) = i p)

/-- The actual cap, retained and overlap deformations all use the same physical clock,
and the two sphere inclusions and signs remain original. -/
theorem actual_ambient_open_cover_at_signed_clock_below (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Clock, t.val < ε ∧ t.val < 1 ∧
      outgoingCappedCore x d t.val = closedBall (0:E4) (Real.sqrt (1-t.val)) ∧
      (IsOpen Ret ∧ IsOpen Caps ∧ Ret ∪ Caps = univ) ∧
      CT01AmbientOutwardSignsAt x d G t ∧
      (letI := actualAmbientTopology x d G
       StrongCore (ct01CurrentCapsOpenCoreInclusion x d G t) ∧
       StrongCore (ct01CurrentRetainedOpenCoreInclusion x d G t) ∧
       StrongCore (ct01CurrentAmbientCompactSeamIntoOverlap x d G t)) ∧
      (∀ s : S,
        let p := ct01_actual_compact_seam_homeomorph x d G t s
        let q : actualTwoCapParameters x d :=
          Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) s
        (ct01CurrentAmbientCompactSeamToCaps x d G t p).val =
          leftInclusion Ov (actualTwoCapPoint x d q) ∧
        (ct01CurrentAmbientCompactSeamToRetained x d G t p).val =
          rightInclusion Ov (actualTwoCapOriginalPoint x d G q)) := by
  obtain ⟨δ,dp,dw,d1,dε,eq⟩ := actualOutgoingCappedCore_is_closedBall_below x d ε hε
  let t : Clock := ⟨δ,dp,by linarith [capAttachmentWidth_pos x d]⟩
  have hout := ct01_exact_outgoing_ball_clause x d δ dp d1 eq
  let r := 1 - t.val / (2 * capAttachmentWidth x d)
  have hr : 0 < r ∧ r < 1 := ct01IncomingClockCore_radius_bounds x d t
  obtain ⟨H,hleft,hzero,hone,hfixed⟩ := ct01_native_ball_strong_retraction (V := E4) r hr.1 hr.2
  have hin : CT01ExactBallRetracts (ct01IncomingClockCore x d t.val) (ct01IncomingClockCore_sub x d t) :=
    ⟨ct01BallCoreRetraction r hr.1,H,hleft,hzero,hone,hfixed⟩
  have hsign : CT01AmbientOutwardSignsAt x d G t := by
    intro side θ v hv
    exact ct01_actual_ambient_outward_first_signs x d G side (θ,t) v hv
  have hopen : IsOpen Ret ∧ IsOpen Caps ∧ Ret ∪ Caps = univ :=
    actual_ambient_open_cover x d G
  refine ⟨t,dε,d1,eq,hopen,hsign,?_,ct01_current_ambient_compact_inclusions_original_posts x d G t⟩
  let := actualAmbientTopology x d G
  refine ⟨ct01_current_caps_open_core_sdr x d G t hout hin,
    ct01_current_retained_open_core_sdr x d G t, ?_⟩
  exact ⟨ct01CurrentAmbientOverlapCompactProjection x d G t,
    ct01CurrentAmbientOverlapAffinePath x d G t,
    ct01_current_ambient_overlap_affine_sdr x d G t⟩

#print axioms actualOutgoingCappedCore_is_closedBall_below
#print axioms actual_ambient_open_cover_at_signed_clock_below
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01AmbientSmallSignedClock
