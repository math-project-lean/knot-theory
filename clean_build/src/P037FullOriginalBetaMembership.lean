import P037FullOriginalBandMembership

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalBeta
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

theorem incoming_beta_image (p : UnitS3 × BandOffset B.gamma) :
    rightInclusion (actualTwoCapOverlap x d S.completion)
      (incomingRetainedPoint x d n hn S anchor B p) ∈
        actual950RetainedBetaImage x d S.completion B.gamma := by
  apply (actual950_retained_beta_readback x d S.completion B.gamma _).mpr
  change actualAttachedTime d.disk (incomingPoint x d n hn S anchor B p) < (1+B.gamma)+1
  rw [incoming_raw_clock]
  have hs := (BandOffset_bounds B.gamma B.gamma_pos p.2).2
  linarith

theorem outgoing_beta_image (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    rightInclusion (actualTwoCapOverlap x d S.completion)
      (outgoingRetainedPoint x d n hn S anchor B p) ∈
        actual950RetainedBetaImage x d S.completion B.gamma := by
  apply (actual950_retained_beta_readback x d S.completion B.gamma _).mpr
  change actualAttachedTime d.disk (outgoingPoint x d n hn S anchor B p) < (1+B.gamma)+1
  rw [outgoing_raw_clock]
  have hs := (BandOffset_bounds B.gamma B.gamma_pos p.2).2
  linarith

#print axioms incoming_beta_image
#print axioms outgoing_beta_image
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalBeta
