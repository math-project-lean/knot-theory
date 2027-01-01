import CT01SourceCapCoreExact
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceIncomingCapCoreSDR
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceTruncatedCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedSuppliedClockRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralCompactQuotientCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "X" => ActualTwoCapAttachment x d G
local notation "e" => (actualTwoCapOverlap x d G)
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSurfaceCompactCoverPullback
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalProductCollar
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
open SourceActualCapSphereCollar SourceActualCapInteriorCollar SourceActualCapSphereCoordinates SourceActualSeifertCap
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceCapCoreExact
open scoped unitInterval
local notation "V2" => EuclideanSpace ℝ (Fin 2)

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

def incomingSameClockRadius (t : T) : ℝ :=
  1-t.val/(2*capAttachmentWidth x d)

theorem actual_CT01_incoming_posted_core_is_literal_disk (t : T)
    (z : physicalIncomingDisk) :
    incomingDiskInDivisor x d G z ∈ ct01SourceCapsCompact x d G t ↔
      z.val ∈ closedBall (0:V2) (incomingSameClockRadius x d t) := by
  let p : outgoingParameterOpen x d := (physicalOutgoingOverlapParam x d G (1,t)).val
  rw [(actual_CT01_source_cap_posting_core_iff x d G t p z).2]
  change physicalPlaneIn z.val ∈ closedBall (0:V4) _ ↔ _
  simp only [mem_closedBall,dist_zero_right,physicalPlaneIn_norm,incomingSameClockRadius]

/-- The native incoming source plane retracts onto its exact incoming cap
core at the ambient-supplied same clock, before posting under its original
open inclusion. -/
theorem actual_CT01_incoming_source_disk_coreSDR (t : T) :
    let r := incomingSameClockRadius x d t
    ∃ h : closedBall (0:V2) r ⊆ (physicalIncomingDisk : Set V2),
    ∃ (ret : C(physicalIncomingDisk,closedBall (0:V2) r))
      (H : C(unitInterval × physicalIncomingDisk,physicalIncomingDisk)),
    let i : C(closedBall (0:V2) r,physicalIncomingDisk) := ContinuousMap.inclusion h
    Function.LeftInverse ret i ∧ (∀ p,H (0,p)=p) ∧
      (∀ p,H (1,p)=i (ret p)) ∧ (∀ u p,H (u,i p)=i p) := by
  intro r
  have b := capAttachmentWidth_pos x d
  have tw : 0<t.val ∧ t.val<capAttachmentWidth x d := t.property
  have dpos : 0<t.val/(2*capAttachmentWidth x d) := div_pos tw.1 (by positivity)
  have dlt : t.val/(2*capAttachmentWidth x d)<1 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith [tw.2])
  have rp : 0<r := by change 0<1-t.val/(2*capAttachmentWidth x d); linarith
  have rl : r<1 := by change 1-t.val/(2*capAttachmentWidth x d)<1; linarith
  let i : C(closedBall (0:V2) r,physicalIncomingDisk) := ct01RadialBallInclusion r rl
  let ret : C(physicalIncomingDisk,closedBall (0:V2) r) := ct01BallCoreRetraction r rp
  obtain ⟨H,inv,h0,h1,hfix⟩ := ct01_native_ball_strong_retraction (V:=V2) r rp rl
  exact ⟨fun _ h => mem_ball.mpr ((mem_closedBall.mp h).trans_lt rl),ret,H,inv,h0,h1,hfix⟩

#print axioms actual_CT01_incoming_posted_core_is_literal_disk
#print axioms actual_CT01_incoming_source_disk_coreSDR
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceIncomingCapCoreSDR
