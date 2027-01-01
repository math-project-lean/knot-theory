import P037PairedAllRetainedSourceDomain
import P037FullOriginalCapCenters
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


open P037FullOriginalCapCenters P037OutgoingOriginalCap

theorem incoming_band_center_sourceDomain (p : UnitS3 × BandOffset w.B.gamma) :
    (incomingCenter x d n hn S anchor w.B p).val ∈
      sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) (allRetainedIndex x d n S)
        (.inr (.inl (incomingCenter x d n hn S anchor w.B p))) :=
  incoming_band_sourceDomain x d n S hn anchor w p
    (.inr (.inl (incomingCenter x d n hn S anchor w.B p)))
    (incomingCenter x d n hn S anchor w.B p).val
    (incoming_center_mem x d n hn S anchor w.B w.Q.D7.charts.beta p)
    (incoming_center_projection x d n hn S anchor w.B w.Q.D7.charts.beta p)

#print axioms incoming_band_center_sourceDomain

theorem outgoing_band_center_sourceDomain (p : OutgoingBoundary x d n × BandOffset w.B.gamma) :
    normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor w.B p) ∈
      sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) (allRetainedIndex x d n S)
        (.inl (outgoingCenter x d n hn S anchor w.B p)) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact outgoing_band_sourceDomain x d n S hn anchor w p
    (.inl (outgoingCenter x d n hn S anchor w.B p))
    (normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor w.B p))
    (outgoing_center_mem x d n hn S anchor w.B w.Q.D7.charts.beta p)
    (outgoing_center_projection x d n hn S anchor w.B w.Q.D7.charts.beta p)

#print axioms outgoing_band_center_sourceDomain

/-- A genuine retained SOURCE lift is constructed at every actual incoming
full-band cap center. No source point, target chart or lift is an input. -/
def incoming_band_sourceLift (p : UnitS3 × BandOffset w.B.gamma) :
    SourceLiftAt (hn:=hn) (β:=w.Q.D7.charts.beta) (index:=allRetainedIndex x d n S)
      (.inr (.inl (incomingCenter x d n hn S anchor w.B p)))
      (incomingCenter x d n hn S anchor w.B p).val :=
  canonicalLift (allRetainedIndex x d n S) _
    ⟨_,incoming_band_center_sourceDomain x d n S hn anchor w p⟩

/-- The actual outgoing full-band SOURCE lift uses the true normalized950
cap center, including its divisor, and the same original Q/B pair. -/
def outgoing_band_sourceLift (p : OutgoingBoundary x d n × BandOffset w.B.gamma) :
    SourceLiftAt (hn:=hn) (β:=w.Q.D7.charts.beta) (index:=allRetainedIndex x d n S)
      (.inl (outgoingCenter x d n hn S anchor w.B p))
      (normalizedCenter x d n hn S (outgoingCenter x d n hn S anchor w.B p)) :=
  canonicalLift (allRetainedIndex x d n S) _
    ⟨_,outgoing_band_center_sourceDomain x d n S hn anchor w p⟩

#print axioms incoming_band_sourceLift
#print axioms outgoing_band_sourceLift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
