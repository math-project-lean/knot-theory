import P037OriginalAllRetainedSource
import P037OriginalAllRetainedDomainJoin
/-! Geometric SOURCE-domain membership on the exact whole original-A band.
The closed original normal/ordinary coverage and genuine GG07 lift law supply
the SOURCE lift; no section value or cap-field premise occurs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open GG28Construction P026FullBundle P026FullFamilyGroupoid
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


open P037OriginalSourceSections P037BandPoints P037FullOriginalBand
open Geometry.GG41Product SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

/-- Any actual original-cap normalized representation of this literal
incoming original-A band point has a genuine retained SOURCE lift. -/
theorem incoming_band_sourceDomain
    (p : UnitS3 × BandOffset w.B.gamma) (i : Normalized809Index x d n S) (y : E4)
    (hy : y∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hp : (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection y=
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (incomingRetainedPoint x d n hn S anchor w.B p)) :
    y∈sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) (allRetainedIndex x d n S) i :=
  incoming_full_band_sourceDomain w.Q.D7.charts w.Q.g w.Q.D5 anchor w.B
    (w.Q.betaEq.trans w.beta_eq) p i y hy hp

#print axioms incoming_band_sourceDomain

/-- The identical SOURCE-only lift construction for the actual outgoing
original-A band, retaining both branch and ordinary source cases. -/
theorem outgoing_band_sourceDomain
    (p : OutgoingBoundary x d n × BandOffset w.B.gamma) (i : Normalized809Index x d n S) (y : E4)
    (hy : y∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hp : (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection y=
      rightInclusion (actualTwoCapOverlap x d S.completion)
        (outgoingRetainedPoint x d n hn S anchor w.B p)) :
    y∈sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) (allRetainedIndex x d n S) i :=
  outgoing_full_band_sourceDomain w.Q.D7.charts w.Q.g w.Q.D5 anchor w.B
    (w.Q.betaEq.trans w.beta_eq) p i y hy hp

#print axioms outgoing_band_sourceDomain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
