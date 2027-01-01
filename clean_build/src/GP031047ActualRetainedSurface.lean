import GP031046ActualConsumerAuditV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def originalSurfacePortion : TopologicalSpace.Opens (Completion.Surface d.disk) := by
  letI := G.surfaceCharts; letI := G.ambientCharts
  exact ⟨(Completion.surfaceMap d.disk) ⁻¹' (capAttachmentOriginalPiece x d G : Set _),
    (capAttachmentOriginalPiece x d G).isOpen.preimage G.surfaceEmbedding.contMDiff.continuous⟩

def originalSurfacePointInPiece (p : originalSurfacePortion x d G) : capAttachmentOriginalPiece x d G :=
  ⟨Completion.surfaceMap d.disk p.val,p.property⟩

def originalSurfacePointInX (p : originalSurfacePortion x d G) : ActualTwoCapAttachment x d G :=
  rightInclusion (actualTwoCapOverlap x d G) (originalSurfacePointInPiece x d G p)

theorem originalSurfacePointInX_smooth (P : GP01Data x d G) :
    letI := G.surfaceCharts
    letI := actualPieceChartedSpace x d G
    ContMDiff (𝓡 2) 𝓘(ℝ,V4) ∞ (originalSurfacePointInX x d G) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.ambientCharts; let := G.ambientManifold
  let := actualPieceChartedSpace x d G
  have hpart : ContMDiff (𝓡 2) 𝓘(ℝ,V4) ∞ (originalSurfacePointInPiece x d G) :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp
      (G.surfaceEmbedding.contMDiff.comp contMDiff_subtype_val)
  have hD : ContMDiff 𝓘(ℝ,V4) 𝓘(ℝ,V4) ∞ (rightInclusion (actualTwoCapOverlap x d G)) :=
    contMDiff_subtype_val.comp (originalPieceDiffeomorph x d G P).contMDiff
  exact hD.comp hpart
#print axioms originalSurfacePointInX_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
