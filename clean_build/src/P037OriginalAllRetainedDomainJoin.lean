import P037OriginalAllRetainedSource
import P037OriginalSourceDomain
import P037FullOriginalSourceCover

/-! Literal readout of the SOURCE-only cap pullback through an actual GG07
selected arrow. The coefficient is the stored original family transition and
the tangent slots are the same actual native derivatives used by GG42. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

open KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier


open P037BandPoints P037FullOriginalBand Geometry.GG41Product Geometry.GG41Original
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
variable (A : GG06Data x d n S hn)
  (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g A.beta)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (hβ : A.beta=B.gamma)

include g D5 hβ in
theorem incoming_full_band_sourceDomain
    (p : UnitS3 × BandOffset B.gamma) (i : Normalized809Index x d n S) (y : E4)
    (hy : y∈(normalized809Family x d n S hn A.beta i).domain)
    (hp : (normalized809Family x d n S hn A.beta i).projection y=
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (incomingRetainedPoint x d n hn S anchor B p)) :
    y∈sourceDomain (hn:=hn) (β:=A.beta) (allRetainedIndex x d n S) i := by
  obtain ⟨j,hj,z,hz,hzq⟩ := P037FullOriginalSourceCover.incoming_normalized_cover
    x d n hn S anchor B A.beta hβ p
  exact sourceDomain_of_source_point A g D5
    (allRetainedIndex x d n S) i y ⟨j,hj⟩ z hy hz (hp.trans hzq.symm)

#print axioms incoming_full_band_sourceDomain

include g D5 hβ in
theorem outgoing_full_band_sourceDomain
    (p : OutgoingBoundary x d n × BandOffset B.gamma) (i : Normalized809Index x d n S) (y : E4)
    (hy : y∈(normalized809Family x d n S hn A.beta i).domain)
    (hp : (normalized809Family x d n S hn A.beta i).projection y=
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (outgoingRetainedPoint x d n hn S anchor B p)) :
    y∈sourceDomain (hn:=hn) (β:=A.beta) (allRetainedIndex x d n S) i := by
  obtain ⟨j,hj,z,hz,hzq⟩ := P037FullOriginalSourceCover.outgoing_normalized_cover
    x d n hn S anchor B A.beta hβ p
  exact sourceDomain_of_source_point A g D5
    (allRetainedIndex x d n S) i y ⟨j,hj⟩ z hy hz (hp.trans hzq.symm)

#print axioms outgoing_full_band_sourceDomain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
