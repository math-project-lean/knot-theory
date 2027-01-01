import GG39bOriginalCore
import GG39bGuardEstimates

/-! Literal original incoming/outgoing end postings. These maps retain the
full native boundary, including the branch axis, and the original raw clock.
The fixed product partitions are the same ones used for the GG41 cylinders
and the GG40 cap tails. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalEnds
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG41Original Geometry.GG41Product
open GG39bFixedGrid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

def incomingPosting (p : IncomingBoundary × Completion.PositiveTime) : Completion.Ambient d.disk :=
  openEndMap (d := d.disk) false (incomingNativeSphereMap n p.1,p.2)
def outgoingPosting (p : OutgoingBoundary x d n × Completion.PositiveTime) : Completion.Ambient d.disk :=
  openEndMap (d := d.disk) true (p.1.val.2,p.2)

theorem incoming_clock (p : IncomingBoundary × Completion.PositiveTime) :
    actualAttachedTime d.disk (incomingPosting x d n p)=p.2.val :=
  actualAttachedTime_openEnd_all d.disk false _
theorem outgoing_clock (p : OutgoingBoundary x d n × Completion.PositiveTime) :
    actualAttachedTime d.disk (outgoingPosting x d n p)=p.2.val :=
  actualAttachedTime_openEnd_all d.disk true _

theorem incoming_in_actual_end (p : IncomingBoundary × Completion.PositiveTime) :
    incomingPosting x d n p∈actualEndOpen S.completion false :=
  ⟨(incomingNativeSphereMap n p.1,p.2),rfl⟩
theorem outgoing_in_actual_end (p : OutgoingBoundary x d n × Completion.PositiveTime) :
    outgoingPosting x d n p∈actualEndOpen S.completion true :=
  ⟨(p.1.val.2,p.2),rfl⟩

include hn in
theorem incoming_projection_invariant (p : IncomingBoundary × Completion.PositiveTime) :
    incomingPosting x d n (GG39bActualDeck.incomingPositive n p.1,p.2)=incomingPosting x d n p := by
  simp only [incomingPosting,GG39bActualDeck.incomingPositive_projection n hn]
theorem outgoing_projection_invariant (p : OutgoingBoundary x d n × Completion.PositiveTime) :
    outgoingPosting x d n (GG39bActualDeck.outgoingPositive x d n hn p.1,p.2)=outgoingPosting x d n p := rfl

def incomingScalar (i : IncomingChartIndex) (k : ℤ) (p : IncomingBoundary × Completion.PositiveTime) : ℝ :=
  GG39bInvariantBoundary.incomingScalar n hn i k (p.1,p.2.val)
def outgoingScalar (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingBoundary x d n × Completion.PositiveTime) : ℝ :=
  GG39bInvariantBoundary.outgoingScalar x d n hn i k (p.1,p.2.val)

theorem incoming_square_sum (p : IncomingBoundary × Completion.PositiveTime) :
    ∑ i,∑ k∈activeGrid p.2.val,incomingScalar n hn i k p^2=1 :=
  GG39bInvariantBoundary.incoming_square_sum n hn (p.1,p.2.val)
theorem outgoing_square_sum (p : OutgoingBoundary x d n × Completion.PositiveTime) :
    ∑ i,∑ k∈activeGrid p.2.val,outgoingScalar x d n hn i k p^2=1 :=
  GG39bInvariantBoundary.outgoing_square_sum x d n hn (p.1,p.2.val)

theorem incoming_scalar_invariant (i : IncomingChartIndex) (k : ℤ)
    (p : IncomingBoundary × Completion.PositiveTime) :
    incomingScalar n hn i k (GG39bActualDeck.incomingPositive n p.1,p.2)=incomingScalar n hn i k p :=
  GG39bInvariantBoundary.incoming_scalar_invariant n hn i k (p.1,p.2.val)
theorem outgoing_scalar_invariant (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingBoundary x d n × Completion.PositiveTime) :
    outgoingScalar x d n hn i k (GG39bActualDeck.outgoingPositive x d n hn p.1,p.2)=
      outgoingScalar x d n hn i k p :=
  GG39bInvariantBoundary.outgoing_scalar_invariant x d n hn i k (p.1,p.2.val)

#print axioms incoming_clock
#print axioms outgoing_projection_invariant
#print axioms incoming_square_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalEnds
