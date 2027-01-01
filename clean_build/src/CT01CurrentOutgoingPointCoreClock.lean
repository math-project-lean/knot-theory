import GP031053CapCoresV2

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPointCoreClock
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapSphereCollar SourceActualCapInteriorCollar
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053

local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "T" => capAttachmentTimeOpen x d

-- A literal closed-core membership test at any supplied cutoff.
theorem ct01_actual_outgoing_point_core_iff (δ : ℝ) (p : UnitS3 × T) :
    (capAttachmentCapPoint x d p).val ∈ outgoingCappedCore x d δ ↔ δ ≤ p.2.val := by
  let E := capInteriorCollarDiffeomorph x d
  let q := capAttachmentParameter x d p
  have ht := capInteriorCollar_time x d (E q)
  rw [E.symm_apply_apply] at ht
  have val : ballDefiner (capAttachmentCapPoint x d p).val = p.2.val := ht.symm
  have target : (capAttachmentCapPoint x d p).val ∈ (capSphereCollar x d).target := (E q).property.1
  have hb : (capAttachmentCapPoint x d p).val ∈ closedBall (0:V4) 1 :=
    ball_subset_closedBall (capAttachmentCapPoint x d p).property
  change (_ ∈ closedBall (0:V4) 1 ∧ ¬ (_ ∈ (capSphereCollar x d).target ∧ ballDefiner _ < δ)) ↔ _
  rw [val]
  simp only [hb,target,true_and,not_lt]

#print axioms ct01_actual_outgoing_point_core_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPointCoreClock
