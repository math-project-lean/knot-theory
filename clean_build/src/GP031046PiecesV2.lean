import GP031046InclusionV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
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
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
variable (P : GP01Data x d G)

include P in
def outgoingPieceDiffeomorph :
    letI := actualPieceChartedSpace x d G
    Diffeomorph 𝓘(ℝ,V4) 𝓘(ℝ,V4) (capAttachmentBall x d)
      (pieceImage (outgoingInclusion_open x d G)) ∞ := by
  letI := actualPieceChartedSpace x d G
  letI := actualOrdinaryIsManifold x d G P
  apply pieceInclusionDiffeomorph
  intro a
  exact ⟨Sum.inl (Sum.inl a),rfl⟩

include P in
def incomingPieceDiffeomorph :
    letI := actualPieceChartedSpace x d G
    Diffeomorph 𝓘(ℝ,V4) 𝓘(ℝ,V4) incomingCapBall
      (pieceImage (incomingInclusion_open x d G)) ∞ := by
  letI := actualPieceChartedSpace x d G
  letI := actualOrdinaryIsManifold x d G P
  apply pieceInclusionDiffeomorph
  intro a
  exact ⟨Sum.inl (Sum.inr a),rfl⟩

include P in
def originalPieceDiffeomorph :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := actualPieceChartedSpace x d G
    Diffeomorph 𝓘(ℝ,V4) 𝓘(ℝ,V4) (capAttachmentOriginalPiece x d G)
      (pieceImage (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G))) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualPieceChartedSpace x d G
  letI := actualOrdinaryIsManifold x d G P
  apply pieceInclusionDiffeomorph
  intro a
  exact ⟨Sum.inr a,rfl⟩

include P in
theorem actualOrdinaryBoundaryless :
    let := actualPieceChartedSpace x d G
    BoundarylessManifold 𝓘(ℝ,V4) (ActualTwoCapAttachment x d G) := by
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  infer_instance

#print axioms outgoingPieceDiffeomorph
#print axioms incomingPieceDiffeomorph
#print axioms originalPieceDiffeomorph
#print axioms actualOrdinaryBoundaryless
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
