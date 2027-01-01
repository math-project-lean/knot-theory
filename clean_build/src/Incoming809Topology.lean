import Registry809ActualFieldsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP942.Rescue809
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
open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
@[reducible] def topologyOfOpen {A : Type*} (t : TopologicalSpace A)
    (_ : @TopologicalSpace.Opens A t) : TopologicalSpace A := t

@[reducible] def actualAmbientTopology : TopologicalSpace (Completion.Ambient d.disk) :=
  topologyOfOpen _ (capAttachmentOriginalPiece x d G)

@[reducible] def quotientTopology : TopologicalSpace (ActualTwoCapAttachment x d G) := by
  letI := actualAmbientTopology x d G
  exact
  @instTopologicalSpaceQuotient _ (collarSetoid (actualTwoCapOverlap x d G)) inferInstance
attribute [local instance] quotientTopology

def outgoingInclusion (q : capAttachmentBall x d) : ActualTwoCapAttachment x d G :=
  leftInclusion (actualTwoCapOverlap x d G) (Sum.inl q)

def incomingInclusion (q : incomingCapBall) : ActualTwoCapAttachment x d G :=
  leftInclusion (actualTwoCapOverlap x d G) (Sum.inr q)

theorem outgoingInclusion_open : IsOpenEmbedding (outgoingInclusion x d G) :=
  (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp IsOpenEmbedding.inl

theorem incomingInclusion_open : IsOpenEmbedding (incomingInclusion x d G) :=
  (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp IsOpenEmbedding.inr

theorem original942_topology_eq : quotientTopology x d G =
 Geometry.GG02.originalNativeFilledAttachmentTopology x d G := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP942.Rescue809
