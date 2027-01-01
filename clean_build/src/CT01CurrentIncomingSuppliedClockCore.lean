import GP031053CapCoresV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapGluing001 SourceActualCapInteriorCollar
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "T" => capAttachmentTimeOpen x d
local notation "b" => capAttachmentWidth x d

def ct01IncomingClockCore (δ : ℝ) : Set V4 :=
  closedBall 0 (1 - δ/(2*b))

theorem ct01_actual_incoming_point_core_iff (δ : ℝ) (p : UnitS3 × T) :
    (incomingAttachmentCapPoint x d p).val ∈ ct01IncomingClockCore x d δ ↔ δ ≤ p.2.val := by
  have bw : 0 < b := capAttachmentWidth_pos x d
  have div : p.2.val / (2*b) ≤ (1/2 : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [p.2.property.2])
  have nonneg : 0 ≤ 1 - p.2.val/(2*b) := by linarith
  change (incomingCapPoint b bw p).val ∈ closedBall (0:V4) (1 - δ/(2*b)) ↔ _
  rw [mem_closedBall,dist_zero_right,incomingCapPoint_value,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg nonneg,mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
  constructor
  · intro h
    have h' : δ/(2*b) ≤ p.2.val/(2*b) := by linarith
    exact (div_le_div_iff₀ (show 0 < 2*b by positivity) (show 0 < 2*b by positivity)).mp h'
      |> (fun h => le_of_mul_le_mul_right h (by positivity))
  · intro h
    have h' := div_le_div_of_nonneg_right h (show 0 ≤ 2*b by positivity)
    linarith

theorem ct01IncomingClockCore_sub (t : T) :
    ct01IncomingClockCore x d t.val ⊆ (incomingCapBall : Set V4) := by
  intro p hp
  have h : dist p (0:V4) ≤ 1-t.val/(2*b) := mem_closedBall.mp hp
  have hb : 0 < b := capAttachmentWidth_pos x d
  have pos : 0 < t.val/(2*b) := div_pos t.property.1 (by positivity)
  exact mem_ball.mpr (by linarith)

/-- The literal incoming cap radius lies inside the native open unit ball
at the caller's supplied physical clock. This does not select a clock. -/
theorem ct01IncomingClockCore_radius_bounds (t : T) :
    0 < 1 - t.val / (2*b) ∧ 1 - t.val / (2*b) < 1 := by
  have hb : 0 < b := capAttachmentWidth_pos x d
  have hb2 : 0 < 2*b := by positivity
  have q0 : 0 < t.val / (2*b) := div_pos t.property.1 hb2
  have q1 : t.val / (2*b) < 1 := (div_lt_iff₀ hb2).2 (by linarith [t.property.2])
  exact ⟨by linarith,by linarith⟩

#print axioms ct01_actual_incoming_point_core_iff
#print axioms ct01IncomingClockCore_sub
#print axioms ct01IncomingClockCore_radius_bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
