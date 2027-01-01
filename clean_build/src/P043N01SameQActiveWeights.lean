import P043N01PhysicalWeightMatching
import P043CompactWeightSameQ

/-! Exact N01 active-copy equalities on the unchanged original same-Q
compact channel and the actual physical auxiliary caps. The compact
equalities are inherited from the constructed logarithmic splice, and the
physical cap values are read through their original branched projections. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01SameQActiveWeights
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037BandPoints P037IncomingAuxiliary P037IncomingGeometry
open P037OutgoingOriginalCap GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open GG39bOriginalNative P043CompactWeight KnotHolonomy.P043OriginalWeight
open P037FullOriginalBand
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "rate" => effectiveRate (reducible:=reducible) (delta:=S.delta)
local notation "wC" => pairedCompactWeight x d n S hn hS anchor w hphi mu

theorem compact_original_active (p : capAttachmentOriginalPiece x d S.completion)
    (hp : actualAttachedTime d.disk p.val < 2 + 5*w.B.gamma/6) :
    (wC).val (copy x d n S p) = (originalBaseWeight S hphi).val p.val :=
  value_original_openCore x d n S hn hS anchor w.B hphi mu p hp

theorem compact_cap_exterior (p : actualTwoCapPieces x d)
    (hp : leftInclusion (actualTwoCapOverlap x d S.completion) p ∉
      openCore x d n S (compactLevels x d n S hn anchor w.B)) :
    (wC).val (leftInclusion (actualTwoCapOverlap x d S.completion) p) =
      coarseCapValue x d n hn S hS anchor w.B rate mu p :=
  value_cap_outside_openCore x d n S hn hS anchor w.B hphi mu p hp

theorem compact_cap_upper_seam (q : actualTwoCapParameters x d)
    (hq : 2*w.B.gamma/3 ≤ parameterOffset x d q) :
    (wC).val (leftInclusion (actualTwoCapOverlap x d S.completion) (actualTwoCapPoint x d q)) =
      coarseCapValue x d n hn S hS anchor w.B rate mu (actualTwoCapPoint x d q) :=
  value_upper_seam x d n S hn hS anchor w.B hphi mu q hq

/-- Exact proof forwarding keeps the unchanged paired atlas and physical
channel arguments while avoiding normalization of their whole records. -/
def incoming_compact_cap_exterior (p : incomingCapBall)
    (hp : leftInclusion (actualTwoCapOverlap x d S.completion) (.inr (incomingNativeBallMap n p)) ∉
      openCore x d n S (compactLevels x d n S hn anchor w.B)) :=
  (compact_cap_exterior x d n S hn hS anchor w hphi mu (.inr (incomingNativeBallMap n p)) hp).trans
    ((incomingCoarseValue_readback x d n hn S anchor w.B (rate false) (mu false) p).trans
      (P043IncomingPhysicalChannel.original_weight x d n hn S hS hAb anchor w.B D26
        (rate false) (mu false) (capPoint x d p)).symm)

def outgoing_compact_cap_exterior (p : Geometry.GG02.Outgoing809.actual962FullPiece x d n)
    (hp : leftInclusion (actualTwoCapOverlap x d S.completion)
        (.inl (outgoingCoarseProjection x d n p)) ∉
      openCore x d n S (compactLevels x d n S hn anchor w.B)) :=
  (compact_cap_exterior x d n S hn hS anchor w hphi mu (.inl (outgoingCoarseProjection x d n p)) hp).trans
    ((outgoingCoarseValue_readback x d n hn S hS anchor w.B (rate true) (mu true) p).trans
      (P043OutgoingPhysical.original_weight x d n hn S hS hAb anchor w.B D26
        (rate true) (mu true)
        (leftInclusion (outgoingActualNativeOverlap x d n hn) (capIndex x d n p))).symm)

def incoming_sameQ_common_band (p : IncomingBoundary × BandOffset w.B.gamma) :=
  (pairedCompactWeight_incoming_band x d n S hn hS anchor w hphi mu p).trans
    (P043IncomingPhysicalChannel.original_weight x d n hn S hS hAb anchor w.B D26
      (rate false) (mu false) (incomingCapPoint x d n hn S anchor w.B p)).symm

def outgoing_sameQ_common_band (p : OutgoingBoundary x d n × BandOffset w.B.gamma) :=
  (pairedCompactWeight_outgoing_band x d n S hn hS anchor w hphi mu p).trans
    (P043OutgoingPhysical.original_weight x d n hn S hS hAb anchor w.B D26
      (rate true) (mu true) (outgoingCapPoint x d n hn S anchor w.B p)).symm

#print axioms compact_original_active
#print axioms compact_cap_upper_seam
#print axioms incoming_compact_cap_exterior
#print axioms outgoing_compact_cap_exterior
#print axioms incoming_sameQ_common_band
#print axioms outgoing_sameQ_common_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01SameQActiveWeights
