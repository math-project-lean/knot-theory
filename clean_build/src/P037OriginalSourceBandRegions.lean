import P037FullOriginalCapCenters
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceBands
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

open Geometry.GG02.NormalizedFamily809
open P037FullOriginalCapCenters P037OutgoingOriginalCap

/-- Literal image of the incoming original-A matching band in the retained
original piece. No auxiliary cap point is used to define this SOURCE region. -/
def incomingSourceBand : Set (ActualTwoCapAttachment x d S.completion) :=
  Set.range (fun p : UnitS3 × BandOffset B.gamma =>
    rightInclusion (actualTwoCapOverlap x d S.completion)
      (incomingRetainedPoint x d n hn S anchor B p))

/-- Literal outgoing original-A matching band, with its own native boundary. -/
def outgoingSourceBand : Set (ActualTwoCapAttachment x d S.completion) :=
  Set.range (fun p : OutgoingBoundary x d n × BandOffset B.gamma =>
    rightInclusion (actualTwoCapOverlap x d S.completion)
      (outgoingRetainedPoint x d n hn S anchor B p))

theorem incomingSourceBand_original_clock {q}
    (hq : q∈incomingSourceBand x d n hn S anchor B) :
    ∃ r : capAttachmentOriginalPiece x d S.completion,
      q=rightInclusion (actualTwoCapOverlap x d S.completion) r ∧
      actualAttachedTime d.disk r.val ∈ Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
  rcases hq with ⟨p,rfl⟩
  exact ⟨incomingRetainedPoint x d n hn S anchor B p,rfl,
    incoming_exact_band x d n hn S anchor B B.gamma rfl p⟩

theorem outgoingSourceBand_original_clock {q}
    (hq : q∈outgoingSourceBand x d n hn S anchor B) :
    ∃ r : capAttachmentOriginalPiece x d S.completion,
      q=rightInclusion (actualTwoCapOverlap x d S.completion) r ∧
      actualAttachedTime d.disk r.val ∈ Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
  rcases hq with ⟨p,rfl⟩
  exact ⟨outgoingRetainedPoint x d n hn S anchor B p,rfl,
    outgoing_exact_band x d n hn S anchor B B.gamma rfl p⟩

theorem incoming_center_in_sourceBand (β : ℝ) (p : UnitS3 × BandOffset B.gamma) :
    (normalized809Family x d n S hn β
      (.inr (.inl (incomingCenter x d n hn S anchor B p)))).projection
        (incomingCenter x d n hn S anchor B p).val ∈ incomingSourceBand x d n hn S anchor B := by
  rw [incoming_center_projection x d n hn S anchor B β p]
  exact ⟨p,rfl⟩

theorem outgoing_center_in_sourceBand (β : ℝ)
    (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    (normalized809Family x d n S hn β
      (.inl (outgoingCenter x d n hn S anchor B p))).projection
        (normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor B p)) ∈
      outgoingSourceBand x d n hn S anchor B := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [outgoing_center_projection x d n hn S anchor B β p]
  exact ⟨p,rfl⟩

#print axioms incomingSourceBand_original_clock
#print axioms outgoingSourceBand_original_clock
#print axioms incoming_center_in_sourceBand
#print axioms outgoing_center_in_sourceBand
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceBands
