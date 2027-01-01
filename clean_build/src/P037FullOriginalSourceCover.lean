import P037FullOriginalBandMembership
import P053N12RetainedNormalizedCover
import P037FullOriginalBetaMembership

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalSourceCover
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

open Geometry.GG02.NormalizedFamily809
open P037FullOriginalBeta P037OriginalSourceCover

theorem incoming_normalized_cover (β : ℝ) (hβ : β=B.gamma)
    (p : UnitS3 × BandOffset B.gamma) :
    ∃ j : Normalized809Index x d n S,
      (∃ r,j=Sum.inr (Sum.inr r)) ∧
      ∃ z : E4, z∈(normalized809Family x d n S hn β j).domain ∧
        (normalized809Family x d n S hn β j).projection z =
          rightInclusion (actualTwoCapOverlap x d S.completion)
            (incomingRetainedPoint x d n hn S anchor B p) := by
  have hb : rightInclusion (actualTwoCapOverlap x d S.completion)
      (incomingRetainedPoint x d n hn S anchor B p) ∈
        actual950RetainedBetaImage x d S.completion β := by
    rw [hβ]
    exact incoming_beta_image x d n hn S anchor B p
  exact retained_normalized_cover x d n S hn β _ hb

theorem outgoing_normalized_cover (β : ℝ) (hβ : β=B.gamma)
    (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    ∃ j : Normalized809Index x d n S,
      (∃ r,j=Sum.inr (Sum.inr r)) ∧
      ∃ z : E4, z∈(normalized809Family x d n S hn β j).domain ∧
        (normalized809Family x d n S hn β j).projection z =
          rightInclusion (actualTwoCapOverlap x d S.completion)
            (outgoingRetainedPoint x d n hn S anchor B p) := by
  have hb : rightInclusion (actualTwoCapOverlap x d S.completion)
      (outgoingRetainedPoint x d n hn S anchor B p) ∈
        actual950RetainedBetaImage x d S.completion β := by
    rw [hβ]
    exact outgoing_beta_image x d n hn S anchor B p
  exact retained_normalized_cover x d n S hn β _ hb

#print axioms incoming_normalized_cover
#print axioms outgoing_normalized_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullOriginalSourceCover
