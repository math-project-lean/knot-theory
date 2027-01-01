import GP031049Immersion
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology



open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
theorem actual_outgoing_surface_geometry
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    let G := S.completion
    letI := actualPieceChartedSpace x d G
    ContMDiff boundaryModel I4 ∞ (fun p : outgoingParameterOpen x d => (pushedOutgoingToFull x d G p).val) ∧
    IsOpenEmbedding (pushedOutgoingToFull x d G) ∧
    (∀p : outgoingParameterOpen x d,
      Injective (mfderiv boundaryModel I4 (fun q : outgoingParameterOpen x d => (pushedOutgoingToFull x d G q).val) p)) ∧
    (∀p : outgoingParameterOpen x d,
      boundaryModel.IsInteriorPoint p.val ∧
      (pushedOutgoingToFull x d G p).val ∈ actualTwoCapDivisor x d G) := by
  refine ⟨outgoingFull_ambient_smooth x d S.completion (actual_same_completion x d n S),
    pushedOutgoingToFull_isOpenEmbedding x d S.completion,
    outgoingFull_ambient_injective_derivative x d S.completion (actual_same_completion x d n S), ?_⟩
  intro p
  refine ⟨outgoingParameter_interior x d p, ?_⟩
  rw [← original_physical_divisor_eq_registered]
  exact (pushedOutgoingToFull x d S.completion p).property
#print axioms actual_outgoing_surface_geometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
