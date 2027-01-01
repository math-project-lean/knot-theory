import P037AuxiliaryBandPoints
import GG39bOriginalBoundedProduct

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalBand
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

def rawTime (s : BandOffset B.gamma) : Completion.PositiveTime :=
  capAttachmentShift x d (bandAttachmentTime x d n hn S anchor B s)

theorem rawTime_value (s : BandOffset B.gamma) :
    (rawTime x d n hn S anchor B s).val=2+s.val := rfl

def incomingPoint (p : UnitS3 × BandOffset B.gamma) : Completion.Ambient d.disk :=
  incomingPosting x d n (p.1,rawTime x d n hn S anchor B p.2)

def outgoingPoint (p : OutgoingBoundary x d n × BandOffset B.gamma) : Completion.Ambient d.disk :=
  outgoingPosting x d n (p.1,rawTime x d n hn S anchor B p.2)

theorem incoming_raw_clock (p : UnitS3 × BandOffset B.gamma) :
    actualAttachedTime d.disk (incomingPoint x d n hn S anchor B p)=2+p.2.val :=
  (incoming_clock x d n _).trans (rawTime_value x d n hn S anchor B p.2)

theorem outgoing_raw_clock (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    actualAttachedTime d.disk (outgoingPoint x d n hn S anchor B p)=2+p.2.val :=
  (outgoing_clock x d n _).trans (rawTime_value x d n hn S anchor B p.2)

theorem incoming_exact_band (β : ℝ) (hβ : β=B.gamma) (p : UnitS3 × BandOffset B.gamma) :
    actualAttachedTime d.disk (incomingPoint x d n hn S anchor B p) ∈
      Ioo (2+β/3) (2+2*β/3) := by
  rw [incoming_raw_clock,hβ]
  exact (P037Matching.matching_band_raw_clock B.gamma p.2.val).mpr p.2.property

theorem outgoing_exact_band (β : ℝ) (hβ : β=B.gamma)
    (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    actualAttachedTime d.disk (outgoingPoint x d n hn S anchor B p) ∈
      Ioo (2+β/3) (2+2*β/3) := by
  rw [outgoing_raw_clock,hβ]
  exact (P037Matching.matching_band_raw_clock B.gamma p.2.val).mpr p.2.property

theorem incoming_retained (p : UnitS3 × BandOffset B.gamma) :
    incomingPoint x d n hn S anchor B p ∈ capAttachmentOriginalPiece x d S.completion := by
  change actualAttachedTime d.disk (incomingPoint x d n hn S anchor B p) < (1+capAttachmentWidth x d)+1
  rw [incoming_raw_clock]
  have hs := (BandOffset_bounds B.gamma B.gamma_pos p.2).2
  have hw : B.gamma < capAttachmentWidth x d := B.gamma_lt_width
  linarith

theorem outgoing_retained (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    outgoingPoint x d n hn S anchor B p ∈ capAttachmentOriginalPiece x d S.completion := by
  change actualAttachedTime d.disk (outgoingPoint x d n hn S anchor B p) < (1+capAttachmentWidth x d)+1
  rw [outgoing_raw_clock]
  have hs := (BandOffset_bounds B.gamma B.gamma_pos p.2).2
  have hw : B.gamma < capAttachmentWidth x d := B.gamma_lt_width
  linarith

def incomingRetainedPoint (p : UnitS3 × BandOffset B.gamma) :
    capAttachmentOriginalPiece x d S.completion :=
  ⟨incomingPoint x d n hn S anchor B p,incoming_retained x d n hn S anchor B p⟩

def outgoingRetainedPoint (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    capAttachmentOriginalPiece x d S.completion :=
  ⟨outgoingPoint x d n hn S anchor B p,outgoing_retained x d n hn S anchor B p⟩

theorem incomingRetainedPoint_exact (p : UnitS3 × BandOffset B.gamma) :
    incomingRetainedPoint x d n hn S anchor B p =
      incomingAttachmentOriginalPoint x d S.completion
        (incomingNativeSphereMap n p.1,bandAttachmentTime x d n hn S anchor B p.2) := rfl

theorem outgoingRetainedPoint_exact (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    outgoingRetainedPoint x d n hn S anchor B p =
      capAttachmentOriginalPoint x d S.completion
        (p.1.val.2,bandAttachmentTime x d n hn S anchor B p.2) := rfl

/-- True compact copied point of this same original-A retained point. -/
theorem incoming_compact_copy (p : UnitS3 × BandOffset B.gamma) :
    GG39bNativeCapScalar.incomingCollarProjection x d n S
      (p.1,bandAttachmentTime x d n hn S anchor B p.2) =
      GG39bOriginalNative.copy x d n S (incomingRetainedPoint x d n hn S anchor B p) := by
  exact GG39bOriginalSeam.incoming_copy x d n S _

theorem outgoing_compact_copy (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    GG39bNativeCapScalar.outgoingProjection x d n S
      (GG39bOriginalSeam.outgoingFullPiece x d n (p.1,bandAttachmentTime x d n hn S anchor B p.2)) =
      GG39bOriginalNative.copy x d n S (outgoingRetainedPoint x d n hn S anchor B p) := by
  exact GG39bOriginalBounded.outgoing_copy x d n S _

#print axioms incoming_exact_band
#print axioms outgoing_exact_band
#print axioms incomingRetainedPoint_exact
#print axioms outgoingRetainedPoint_exact
#print axioms incoming_compact_copy
#print axioms outgoing_compact_copy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalBand
