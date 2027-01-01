import P037FullOriginalBandMembership
import P037IncomingCapCenter
import P037OutgoingOriginalCapPointMap

/-! Literal original-A full-native band postings, including branch axes,
inside the unchanged retained original piece. These are point/base/clock
identities; the native metric and Hodge transport are separate theorems. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalCapCenters
open P037BandPoints GG39bOriginalEnds
open Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

open P037FullOriginalBand
open Geometry.GG02.OriginalBeta809

open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open P037IncomingCenter P037OutgoingOriginalCap

def incomingCenter (p : UnitS3 × BandOffset B.gamma) : incomingCapBall :=
  incomingAttachmentCapPoint x d (p.1,bandAttachmentTime x d n hn S anchor B p.2)

def outgoingCenter (p : OutgoingBoundary x d n × BandOffset B.gamma) : actual962FullPiece x d n :=
  GG39bOriginalSeam.outgoingFullPiece x d n
    (p.1,bandAttachmentTime x d n hn S anchor B p.2)

theorem incoming_center_mem (β : ℝ) (p : UnitS3 × BandOffset B.gamma) :
    (incomingCenter x d n hn S anchor B p).val ∈
      (normalized809Family x d n S hn β
        (.inr (.inl (incomingCenter x d n hn S anchor B p)))).domain := by
  change (incomingCenter x d n hn S anchor B p).val ∈
    (incoming863InverseChart (incomingCenter x d n hn S anchor B p)).source
  rw [(incoming949_chart_exact _).1]
  exact (incomingCenter x d n hn S anchor B p).property

theorem incoming_center_projection (β : ℝ) (p : UnitS3 × BandOffset B.gamma) :
    (normalized809Family x d n S hn β
      (.inr (.inl (incomingCenter x d n hn S anchor B p)))).projection
        (incomingCenter x d n hn S anchor B p).val =
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (incomingRetainedPoint x d n hn S anchor B p) := by
  let c := incomingCenter x d n hn S anchor B p
  have hc : incoming863InverseChart c c.val=c := by
    apply Subtype.ext
    exact (incoming949_chart_exact c).2.2 c.val (by
      rw [(incoming949_chart_exact c).1]
      exact c.property)
  change Geometry.GP942.Rescue809.incomingInclusion x d S.completion
    (incomingNativeBallMap n (incoming863InverseChart c c.val))=_
  rw [hc]
  exact incoming_compact_copy x d n hn S anchor B p

theorem outgoing_center_mem [NeZero n] (β : ℝ) (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor B p) ∈
      (normalized809Family x d n S hn β
        (.inl (outgoingCenter x d n hn S anchor B p))).domain :=
  normalizedCenter_mem x d n hn S _

theorem outgoing_center_projection [NeZero n] (β : ℝ)
    (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    (normalized809Family x d n S hn β
      (.inl (outgoingCenter x d n hn S anchor B p))).projection
        (normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor B p)) =
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (outgoingRetainedPoint x d n hn S anchor B p) :=
  (normalizedCenter_original_projection x d n hn S _).trans
    (outgoing_compact_copy x d n hn S anchor B p)

#print axioms incoming_center_mem
#print axioms incoming_center_projection
#print axioms outgoing_center_mem
#print axioms outgoing_center_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalCapCenters
