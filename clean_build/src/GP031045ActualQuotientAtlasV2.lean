import GP031044OriginalFieldRecord
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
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

abbrev Piece := actualTwoCapPieces x d ⊕ capAttachmentOriginalPiece x d G

/-- The charts use the exact three ordinary smooth pieces, lifted along the literal quotient embeddings. -/
def actualPieceChart : Piece x d G → OpenPartialHomeomorph (ActualTwoCapAttachment x d G) V4 := by
  let := G.ambientCharts
  exact fun
    | Sum.inl (Sum.inl q) => (chartAt V4 q).lift_openEmbedding (outgoingInclusion_open x d G)
    | Sum.inl (Sum.inr q) => (chartAt V4 q).lift_openEmbedding (incomingInclusion_open x d G)
    | Sum.inr q => (chartAt V4 q).lift_openEmbedding (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G))

theorem actualPieceChart_source (p : Piece x d G) :
    collarQuotient (actualTwoCapOverlap x d G) p ∈ (actualPieceChart x d G p).source := by
  let := G.ambientCharts
  rcases p with (p|p)|p
  · rw [actualPieceChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨p,mem_chart_source V4 p,rfl⟩
  · rw [actualPieceChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨p,mem_chart_source V4 p,rfl⟩
  · rw [actualPieceChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨p,mem_chart_source V4 p,rfl⟩

/-- Charted space on the literal existing GluedCollar quotient, with no replacement topology. -/
@[instance_reducible] def actualPieceChartedSpace : ChartedSpace V4 (ActualTwoCapAttachment x d G) where
  atlas := range (actualPieceChart x d G)
  chartAt q := actualPieceChart x d G (collarRepresentative (actualTwoCapOverlap x d G) q)
  mem_chart_source q := by
    have h := actualPieceChart_source x d G (collarRepresentative (actualTwoCapOverlap x d G) q)
    rwa [collarRepresentative_spec] at h
  chart_mem_atlas q := ⟨_,rfl⟩

#print axioms actualPieceChartedSpace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
