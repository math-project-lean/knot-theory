import CT01CurrentLiteralCompactQuotientCover
import CT01CurrentRetainedSuppliedClockRetraction
import CT01CurrentFixedClockSeamHomeomorph
import GP031053ActualCompactSurface
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSurfaceCompactCoverPullback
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

def ct01SourceRetainedCompact (t : T) : Set Y :=
  Subtype.val ⁻¹' range (ct01CompactRetainedInsertion x d G t)
def ct01SourceCapsCompact (t : T) : Set Y :=
  Subtype.val ⁻¹' range (ct01CompactBothCapsInsertion x d G t)

private theorem ct01ActualRetainedCompactPosting_cont (t : T) :
    Continuous (ct01CompactRetainedInsertion x d G t) := by
  let := actualAmbientTopology x d G
  exact (rightInclusion_isOpenEmbedding e).continuous.comp
    (ct01_sharedClockRetainedInclusion x d G t).continuous

private theorem ct01ActualCapsCompactPosting_cont (t : T) :
    Continuous (ct01CompactBothCapsInsertion x d G t) := by
  let A := outgoingCappedCore x d t.val
  let B := ct01IncomingClockCore x d t.val
  let a : A → capAttachmentBall x d :=
    fun p => ⟨p.val,outgoingCappedCore_sub_ball x d t.val t.property.1 p.property⟩
  let b : B → incomingCapBall :=
    fun p => ⟨p.val,ct01IncomingClockCore_sub x d t p.property⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : Continuous b := continuous_subtype_val.subtype_mk _
  have c : Continuous (Sum.map a b) :=
    (continuous_inl.comp ha).sumElim (continuous_inr.comp hb)
  exact (leftInclusion_isOpenEmbedding e).continuous.comp c

/-- Pull back the exact compact cover to the actual original physical
surface at the supplied t. The compact intersection is not identified here. -/
theorem ct01_actual_source_compact_cover_pullback (t : T) :
    IsCompact (ct01SourceRetainedCompact x d G t) ∧ IsCompact (ct01SourceCapsCompact x d G t) ∧
    ct01SourceCapsCompact x d G t ∪ ct01SourceRetainedCompact x d G t = univ := by
  let := actualAmbientTopology x d G
  let := originalSigma_compact x d G
  let := ct01_current_quotient_hausdorff x d G
  let : CompactSpace (originalClosedTruncation x d (2+t.val)) :=
    isCompact_iff_compactSpace.mp (originalClosedTruncation_compact x d G _
      (by linarith [t.property.1]))
  let : CompactSpace (outgoingCappedCore x d t.val) :=
    isCompact_iff_compactSpace.mp (outgoingCappedCore_compact x d t.val)
  let : CompactSpace (ct01IncomingClockCore x d t.val) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (x:= (0:V4)) (r:= _))
  have r : IsCompact (ct01SourceRetainedCompact x d G t) :=
    ((isCompact_range (ct01ActualRetainedCompactPosting_cont x d G t)).isClosed.preimage
      continuous_subtype_val).isCompact
  have c : IsCompact (ct01SourceCapsCompact x d G t) :=
    ((isCompact_range (ct01ActualCapsCompactPosting_cont x d G t)).isClosed.preimage
      continuous_subtype_val).isCompact
  refine ⟨r,c,?_⟩
  change (Subtype.val : Y → X) ⁻¹' (range (ct01CompactBothCapsInsertion x d G t) ∪
    range (ct01CompactRetainedInsertion x d G t)) = univ
  rw [ct01_actual_compact_common_clock_cover,preimage_univ]

#print axioms ct01_actual_source_compact_cover_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSurfaceCompactCoverPullback
