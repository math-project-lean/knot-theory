import CT01CurrentSurfaceCompactCoverPullback
import GP031055ActualRayDescent
import CT01CurrentOutgoingPhysicalProductCollar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceCapCoreExact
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

/-- The exact source cap core preserves the original cap labels and is tested
on the literal cap embedding, not on an independently chosen compact disk. -/
theorem actual_CT01_source_cap_posting_core_iff (t : T) (p : outgoingParameterOpen x d)
    (z : physicalIncomingDisk) :
    (pushedOutgoingToFull x d G p ∈ ct01SourceCapsCompact x d G t ↔
      (pushedOutgoing x d p).val.val ∈ outgoingCappedCore x d t.val) ∧
    (incomingDiskInDivisor x d G z ∈ ct01SourceCapsCompact x d G t ↔
      (incomingDiskToBall z).val ∈ ct01IncomingClockCore x d t.val) := by
  constructor
  · change leftInclusion e (Sum.inl (pushedOutgoing x d p).val) ∈ range (ct01CompactBothCapsInsertion x d G t) ↔ _
    constructor
    · rintro ⟨a,ha⟩
      have eq := (leftInclusion_isOpenEmbedding e).injective ha
      rcases a with a|a
      · exact congrArg Subtype.val (Sum.inl.inj eq) ▸ a.property
      · cases eq
    · intro hp
      exact ⟨Sum.inl ⟨(pushedOutgoing x d p).val.val,hp⟩,rfl⟩
  · change leftInclusion e (Sum.inr (incomingDiskToBall z)) ∈ range (ct01CompactBothCapsInsertion x d G t) ↔ _
    constructor
    · rintro ⟨a,ha⟩
      have eq := (leftInclusion_isOpenEmbedding e).injective ha
      rcases a with a|a
      · cases eq
      · exact congrArg Subtype.val (Sum.inr.inj eq) ▸ a.property
    · intro hz
      exact ⟨Sum.inr ⟨(incomingDiskToBall z).val,hz⟩,rfl⟩

/-- Every point of the actual outgoing source piece excluded by the SAME t
compact core already lies on the genuine working-knot physical collar,
with its exact angular coordinate and strictly earlier depth. -/
theorem actual_CT01_outgoing_source_outside_core_is_low_collar
    (t : T) (p : outgoingParameterOpen x d)
    (hout : pushedOutgoingToFull x d G p ∉ ct01SourceCapsCompact x d G t) :
    ∃ (θ : Circle) (s : T), s.val < t.val ∧
      ct01CurrentOutgoingPhysicalProduct x d G (θ,s) = pushedOutgoingToFull x d G p := by
  let y : capAttachmentBall x d := (pushedOutgoing x d p).val
  have ncore : y.val ∉ outgoingCappedCore x d t.val := by
    intro H
    apply hout
    exact ⟨Sum.inl ⟨y.val,H⟩,rfl⟩
  have bs : y.val ∈ closedBall (0:V4) 1 := ball_subset_closedBall y.property
  have hc : y.val ∈ (capSphereCollar x d).target ∧ ballDefiner y.val < t.val := by
    by_contra H
    exact ncore ⟨bs,H⟩
  have hn : ‖y.val‖ < 1 := (mem_ball_zero_iff.mp y.property)
  have hp : 0 < ballDefiner y.val := by
    rw [ballDefiner,real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg y.val]
  let E := capInteriorCollarDiffeomorph x d
  let a : capInteriorCollarOpen x d := ⟨y.val,hc.1,hp⟩
  let u := E.symm a
  have hu : u.val.2 = ballDefiner y.val := capInteriorCollar_time x d a
  have hs : u.val.2 ∈ (T : Set ℝ) := ⟨hu.symm ▸ hp,hu.symm ▸ hc.2.trans t.property.2⟩
  let s : T := ⟨u.val.2,hs⟩
  have hy : y.val ∈ sourceCapDivisor x d := (pushedOutgoing x d p).property
  obtain ⟨θ,eq⟩ := (capInteriorCollar_inverse_divisor_iff x d a).mp hy
  have param : capAttachmentParameter x d (d.representative θ,s) = u := Subtype.ext (Prod.ext eq rfl)
  have eqcap : capAttachmentCapPoint x d (d.representative θ,s) = y := by
    apply Subtype.ext
    change (E (capAttachmentParameter x d (d.representative θ,s))).val = y.val
    rw [param,E.apply_symm_apply]
  have hst : s.val < t.val := by
    change u.val.2 < t.val
    rw [hu]
    exact hc.2
  refine ⟨θ,s,hst,Subtype.ext ?_⟩
  change leftInclusion e (Sum.inl (pushedOutgoing x d (physicalOutgoingOverlapParam x d G (θ,s)).val).val) =
    leftInclusion e (Sum.inl y)
  rw [physicalOutgoingOverlapParam_point,eqcap]

#print axioms actual_CT01_source_cap_posting_core_iff
#print axioms actual_CT01_outgoing_source_outside_core_is_low_collar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SourceCapCoreExact
