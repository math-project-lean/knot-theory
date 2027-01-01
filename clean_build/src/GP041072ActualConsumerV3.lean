import GP041072GlobalV7
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041072
open GP041071
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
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
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
theorem same_original_smooth_ambient_orientation (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    letI := actualPieceChartedSpace x d S.completion
    ∃ O : SmoothOrientation (n:=4) (ActualTwoCapAttachment x d S.completion),
      ∀ q w, 0 < O.topForm q w ↔ positiveQuotientFrame x d S.completion q w :=
  actualSmoothOrientation_exists x d S.completion (GP031044Record.actual_same_completion x d n S)
#print axioms same_original_smooth_ambient_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041072
