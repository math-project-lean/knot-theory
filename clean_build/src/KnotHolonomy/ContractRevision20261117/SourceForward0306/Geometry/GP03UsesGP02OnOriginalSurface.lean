import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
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
open Geometry.GP01 Geometry.GP02 SourceActualTwoCapGluing001 SourceOpenCollarGluing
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

/-- GP03 uses the literal retained part of the original surface on the actual
ordinary smooth X. The cap-surface attachments are distinct next GP03 obligations. -/
theorem originalSurfacePointInX_smooth (P : GP01Data x d G) (B : GP02Data x d G) :
    letI := G.surfaceCharts
    letI := B.ordinaryCharts
    ContMDiff (𝓡 2) 𝓘(ℝ,V4) ∞ (originalSurfacePointInX x d G) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.ambientCharts; letI := G.ambientManifold
  have hD' : (letI := actualPieceChartedSpace x d G;
      ContMDiff 𝓘(ℝ,V4) 𝓘(ℝ,V4) ∞ (rightInclusion (actualTwoCapOverlap x d G))) := by
    letI := actualPieceChartedSpace x d G
    exact contMDiff_subtype_val.comp (originalPieceDiffeomorph x d G P).contMDiff
  letI := B.ordinaryCharts
  have hpart : ContMDiff (𝓡 2) 𝓘(ℝ,V4) ∞ (originalSurfacePointInPiece x d G) :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp
      (G.surfaceEmbedding.contMDiff.comp contMDiff_subtype_val)
  have hD : ContMDiff 𝓘(ℝ,V4) 𝓘(ℝ,V4) ∞ (rightInclusion (actualTwoCapOverlap x d G)) := by
    change @ContMDiff ℝ _ V4 _ _ V4 _ 𝓘(ℝ,V4)
      (capAttachmentOriginalPiece x d G) _ _ V4 _ _ V4 _ 𝓘(ℝ,V4)
      (ActualTwoCapAttachment x d G) _ B.ordinaryCharts ∞ _ 
    rw [B.ordinaryCharts_eq]
    exact hD'
  exact hD.comp hpart

def actualGP03OriginalSurface (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :=
  originalSurfacePointInX_smooth x d S.completion (actualGP01 x d n S) (actualGP02 x d n S)

#print axioms actualGP03OriginalSurface
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
