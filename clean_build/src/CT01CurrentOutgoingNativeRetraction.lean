import CT01CurrentOutgoingPhysicalClosedBall
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
section NativeClamp
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (r : ℝ) (rpos : 0 < r) (rlt : r < 1)
local notation "B" => ball (0:V) 1
local notation "K" => closedBall (0:V) r

def ct01RadialBallInclusion : C(K,B) :=
  ContinuousMap.inclusion fun _ hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt rlt)

private def ct01_clamp_ambient (y : V) : V := (r / max r ‖y‖) • y

include rpos in
private theorem ct01_clamp_continuous : Continuous (ct01_clamp_ambient (V:=V) r) :=
  (continuous_const.div (continuous_const.max continuous_norm) (fun y =>
     ne_of_gt (rpos.trans_le (le_max_left r ‖y‖)))).smul continuous_id

include rpos in
private theorem ct01_clamp_in_core (y : V) : ct01_clamp_ambient r y ∈ K := by
  rw [mem_closedBall,dist_zero_right,ct01_clamp_ambient,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg rpos.le (rpos.trans_le (le_max_left _ _)).le)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (rpos.trans_le (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) rpos.le

include rpos in
private theorem ct01_clamp_fixed (y : V) (hy : y ∈ K) : ct01_clamp_ambient r y = y := by
  have hy' : ‖y‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hy
  rw [ct01_clamp_ambient,max_eq_left hy',div_self rpos.ne',one_smul]

def ct01BallCoreRetraction : C(B,K) :=
  ⟨fun y => ⟨ct01_clamp_ambient r y.val,ct01_clamp_in_core r rpos y.val⟩,
     ((ct01_clamp_continuous r rpos).comp continuous_subtype_val).subtype_mk _⟩

private def ct01_clamp_blend (p : unitInterval × B) : V :=
  (1-p.1.val) • p.2.val + p.1.val • ct01_clamp_ambient r p.2.val

include rpos rlt in
private theorem ct01_clamp_blend_in_ball (p : unitInterval × B) :
    ct01_clamp_blend r p ∈ B := by
  have hq : ct01_clamp_ambient r p.2.val ∈ B :=
    mem_ball.mpr ((mem_closedBall.mp (ct01_clamp_in_core r rpos p.2.val)).trans_lt rlt)
  exact (convex_ball (0:V) 1) p.2.property hq
    (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)

/-- Strong deformation onto the literal compact closed ball in the same
ball chart, fixing every compact-ball point at every time. -/
theorem ct01_native_ball_strong_retraction :
    ∃ (H : C(unitInterval × B,B)),
      Function.LeftInverse (ct01BallCoreRetraction (V:=V) r rpos) (ct01RadialBallInclusion r rlt) ∧
      (∀ p, H (0,p) = p) ∧
      (∀ p, H (1,p) = ct01RadialBallInclusion r rlt (ct01BallCoreRetraction r rpos p)) ∧
      (∀ u, ∀ p : K, H (u,ct01RadialBallInclusion r rlt p) = ct01RadialBallInclusion r rlt p) := by
  have cA : Continuous (fun p : unitInterval × B => p.1.val) := continuous_subtype_val.comp continuous_fst
  have cB : Continuous (fun p : unitInterval × B => p.2.val) := continuous_subtype_val.comp continuous_snd
  have cp : Continuous (ct01_clamp_blend (V:=V) r) :=
    ((continuous_const.sub cA).smul cB).add (cA.smul ((ct01_clamp_continuous r rpos).comp cB))
  let H : C(unitInterval × B,B) :=
    ⟨fun p => ⟨ct01_clamp_blend r p,ct01_clamp_blend_in_ball r rpos rlt p⟩,cp.subtype_mk _⟩
  refine ⟨H,fun p => Subtype.ext (ct01_clamp_fixed r rpos p.val p.property),?_,?_,?_⟩
  · intro p
    apply Subtype.ext
    change (1-(0:ℝ)) • p.val + (0:ℝ) • ct01_clamp_ambient r p.val = _
    simp
  · intro p
    apply Subtype.ext
    change (1-(1:ℝ)) • p.val + (1:ℝ) • ct01_clamp_ambient r p.val = _
    simp [ct01BallCoreRetraction,ct01RadialBallInclusion]
  · intro u p
    apply Subtype.ext
    change (1-u.val) • p.val + u.val • ct01_clamp_ambient r p.val = p.val
    rw [ct01_clamp_fixed r rpos p.val p.property,←add_smul]
    simp
end NativeClamp

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalBall
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The inclusion used by the strong retraction is literal on both ball
carriers; all points already on the chosen core are fixed. -/
def CT01ExactBallRetracts (K : Set E4) (h : K ⊆ ball (0:E4) 1) : Prop :=
  let i : C(K,ball (0:E4) 1) := ContinuousMap.inclusion h
  ∃ (r : C(ball (0:E4) 1,K)) (H : C(unitInterval × ball (0:E4) 1,ball (0:E4) 1)),
    Function.LeftInverse r i ∧ (∀ p,H (0,p) = p) ∧ (∀ p,H (1,p) = i (r p)) ∧
    (∀ u p,H (u,i p) = i p)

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

private theorem ct01_exact_outgoing_ball_clause (δ : ℝ) (dp : 0 < δ) (d1 : δ < 1)
    (eq : outgoingCappedCore x d δ = closedBall (0:E4) (Real.sqrt (1-δ))) :
    CT01ExactBallRetracts (outgoingCappedCore x d δ) (outgoingCappedCore_sub_ball x d δ dp) := by
  refine ct01_exact_ball_transport _ _ (Real.sqrt_pos.2 (by linarith)) ?_ eq
    (outgoingCappedCore_sub_ball x d δ dp)
  have h := Real.sq_sqrt (show 0 ≤ 1-δ by linarith)
  nlinarith [Real.sqrt_nonneg (1-δ)]

/-- Retraction of the literal outgoing physical open cap ball onto its own
compact core, at the unchanged width supplied by the checked ball equality. -/
theorem actualOutgoingCappedCore_stronglyRetracts :
    ∃ δ : ℝ, ∃ dp : 0 < δ, δ < capAttachmentWidth x d / 2 ∧ δ < 1 ∧
      outgoingCappedCore x d δ = closedBall (0:E4) (Real.sqrt (1-δ)) ∧
      CT01ExactBallRetracts (outgoingCappedCore x d δ) (outgoingCappedCore_sub_ball x d δ dp) := by
  obtain ⟨δ,dp,dw,d1,eq⟩ := actualOutgoingCappedCore_is_closedBall x d
  exact ⟨δ,dp,dw,d1,eq,ct01_exact_outgoing_ball_clause x d δ dp d1 eq⟩

#print axioms actualOutgoingCappedCore_stronglyRetracts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
