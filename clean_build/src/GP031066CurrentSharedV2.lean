import GP031066SharedAtlasV2
import GP031052ActualSurfaceConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031066Current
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
attribute [local instance] GP031066SharedAtlas.quotientTopology
theorem current_chart_to_shared : GP031045V2.actualPieceChartedSpace x d G =
    GP031066SharedAtlas.actualPieceChartedSpace x d G := rfl

theorem actual_surface_in_shared_atlas (P : GP031044Record.GP01Data x d G) :
    letI := GP031050.originalSigmaChartedSpace x d G
    letI := GP031066SharedAtlas.actualPieceChartedSpace x d G
    ContMDiff (𝓡 2) 𝓘(ℝ,V4) ∞
      (Subtype.val : GP031050.OriginalSigma x d G → ActualTwoCapAttachment x d G) := by
  rw [← current_chart_to_shared]
  exact GP031052.originalSigma_inclusion_smooth x d G P
#print axioms current_chart_to_shared
#print axioms actual_surface_in_shared_atlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031066Current
