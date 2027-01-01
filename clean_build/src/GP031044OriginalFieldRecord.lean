import GP031044ActualOrientedOverlap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044

/-- Oriented ordinary diffeomorphisms on the literal full outgoing and incoming
collars of the original completion. The physical clock and charts are retained. -/
abbrev GP01Data := _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP01Data

def buildGP01 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : GP01Data x d G where
  outgoing := GP031043OverlapV2.physicalOutgoingOverlapDiffeomorph x d G
  incoming := GP031043OverlapV2.physicalIncomingOverlapDiffeomorph x d G
  outgoing_source := GP031043OverlapV2.physicalOutgoingOverlap_source_iff x d G
  incoming_source := GP031043OverlapV2.physicalIncomingOverlap_source_iff x d G
  outgoing_forward := GP031043OverlapV2.physicalOutgoingOverlap_forward x d G
  incoming_forward := GP031043OverlapV2.physicalIncomingOverlap_forward x d G
  outgoing_inverse := GP031043OverlapV2.physicalOutgoingOverlap_inverse x d G
  incoming_inverse := GP031043OverlapV2.physicalIncomingOverlap_inverse x d G
  outgoing_oriented := GP031044.physicalOutgoingOverlap_oriented x d G
  incoming_oriented := GP031044.physicalIncomingOverlap_oriented x d G

#print axioms buildGP01

def actual_same_completion (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw d.disk n x.omega) : GP01Data x d S.completion :=
  buildGP01 x d S.completion
#print axioms actual_same_completion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
