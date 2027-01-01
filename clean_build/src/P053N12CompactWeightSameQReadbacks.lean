import P053N12CompactWeightReadbacks
import P053N12CompactWeightSameQ
/-! The literal original same-Q compact weight. Its values are unchanged;
only the proof of native smoothness uses the stored equality Q.D7=B.D.
Compact lower, reciprocal and finite native jet bounds are consequences. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 160000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open P037SameWitness P037BandPoints P037FullOriginalBand GG39bOriginalNative Geometry.GG41Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (w : Paired x d n S hn anchor)
  {reducible : Bool→Prop} {delta : Bool→ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight) (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

theorem pairedCompactWeight_incoming_band (p : UnitS3×BandOffset w.B.gamma) :
    (pairedCompactWeight x d n S hn hS anchor w hphi mu).val
      (copy x d n S (incomingRetainedPoint x d n hn S anchor w.B p))=
      P043N01CapWeights.Incoming.value x d n hn S anchor w.B
        (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=delta) false)
        (mu false) (P037BandPoints.incomingCapPoint x d n hn S anchor w.B p) := by
  exact incoming_common_band x d n S hn hS anchor w.B hphi mu p

theorem pairedCompactWeight_outgoing_band (p : OutgoingBoundary x d n×BandOffset w.B.gamma) :
    (pairedCompactWeight x d n S hn hS anchor w hphi mu).val
      (copy x d n S (outgoingRetainedPoint x d n hn S anchor w.B p))=
      P043N01CapWeights.Outgoing.value x d n hn S hS anchor w.B
        (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=delta) true)
        (mu true) (P037BandPoints.outgoingCapPoint x d n hn S anchor w.B p) := by
  exact outgoing_common_band x d n S hn hS anchor w.B hphi mu p

#print axioms pairedCompactWeight_incoming_band
#print axioms pairedCompactWeight_outgoing_band

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
