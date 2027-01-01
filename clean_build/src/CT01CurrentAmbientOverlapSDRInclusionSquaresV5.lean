import CT01CurrentAmbientOverlapInclusionsV4
import CT01CurrentAmbientCapsOpenSDRV2
import CT01CurrentAmbientRetainedOpenSDR
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapSDRInclusionSquaresV5
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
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
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "e" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G


local notation "T" => capAttachmentTimeOpen x d
local notation "S" => (UnitS3 ⊕ UnitS3)
local notation "K" => (fun t : T => (range (ct01CompactBothCapsInsertion x d G t) ∩
  range (ct01CompactRetainedInsertion x d G t)))


local notation "Caps" => ambientCapsOpen x d G
local notation "Ret" => ambientRetainedOpen x d G


/-- Literal compact seam maps into both *native* compact cores, with
their two strict squares in the actual ambient CP1222 open ranges.
The return maps are the actual continuous retractions of the two native
SDRs at this same clock. No claim about W's chosen deformation commuting
pointwise with either retraction is made. -/
theorem ct01_current_ambient_sdr_inclusion_squares (t : T)
    (hout : CT01ExactBallRetracts (outgoingCappedCore x d t.val)
        (outgoingCappedCore_sub_ball x d t.val t.property.1))
    (hin : CT01ExactBallRetracts (ct01IncomingClockCore x d t.val)
        (ct01IncomingClockCore_sub x d t)) :
    letI := actualAmbientTopology x d G
    let iC := ct01CurrentAmbientCompactSeamIntoOverlap x d G t
    let iA := ct01CurrentCapsOpenCoreInclusion x d G t
    let iB := ct01CurrentRetainedOpenCoreInclusion x d G t
    let jA := ContinuousMap.inclusion (inter_subset_left : Caps ∩ Ret ⊆ Caps)
    let jB := ContinuousMap.inclusion (inter_subset_right : Caps ∩ Ret ⊆ Ret)
    ∃ (rA : C(↥Caps,
        ↥(outgoingCappedCore x d t.val) ⊕ ↥(ct01IncomingClockCore x d t.val)))
      (rB : C(↥Ret,originalClosedTruncation x d (2+t.val))),
      Function.LeftInverse rA iA ∧ Function.LeftInverse rB iB ∧
      jA.comp iC = iA.comp (rA.comp (jA.comp iC)) ∧
      jB.comp iC = iB.comp (rB.comp (jB.comp iC)) := by
  let := actualAmbientTopology x d G
  let iA := ct01CurrentCapsOpenCoreInclusion x d G t
  let iB := ct01CurrentRetainedOpenCoreInclusion x d G t
  obtain ⟨rA,_,invA,_,_,_⟩ := ct01_current_caps_open_core_sdr x d G t hout hin
  obtain ⟨rB,_,invB,_,_,_⟩ := ct01_current_retained_open_core_sdr x d G t
  refine ⟨rA,rB,invA,invB,?_,?_⟩
  · apply ContinuousMap.ext
    intro p
    let z := ct01CurrentAmbientCompactSeamToCaps x d G t p
    obtain ⟨a,ha⟩ := p.property.1
    have h : iA a = z := by
      apply Subtype.ext
      exact (ct01_current_caps_open_core_inclusion_readback x d G t a).trans
        (ha.trans (ct01_current_ambient_compact_inclusions_readback x d G t p).1.symm)
    change z = iA (rA z)
    rw [← h,invA a]
  · apply ContinuousMap.ext
    intro p
    let z := ct01CurrentAmbientCompactSeamToRetained x d G t p
    obtain ⟨b,hb⟩ := p.property.2
    have h : iB b = z := by
      apply Subtype.ext
      exact (ct01_current_retained_open_core_inclusion_readback x d G t b).trans
        (hb.trans (ct01_current_ambient_compact_inclusions_readback x d G t p).2.symm)
    change z = iB (rB z)
    rw [← h,invB b]

#print axioms ct01_current_ambient_sdr_inclusion_squares
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapSDRInclusionSquaresV5
