import GP031048Tangent
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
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
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology

local notation "I4" => 𝓘(ℝ,V4)
local notation "I2" => 𝓡 2

local notation "V2" => EuclideanSpace ℝ (Fin 2)

open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
theorem actual_incoming_surface_geometry
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    let G := S.completion
    letI := actualPieceChartedSpace x d G
    ContMDiff I2 I4 ∞ (incomingDiskPointInX x d G) ∧
    IsOpenEmbedding (incomingDiskInDivisor x d G) ∧
    (∀z : physicalIncomingDisk,
      Injective (mfderiv I2 I4 (incomingDiskPointInX x d G) z)) ∧
    (∀z : physicalIncomingDisk,
      incomingDiskPointInX x d G z ∈ actualTwoCapDivisor x d G) := by
  let := actualPieceChartedSpace x d S.completion
  let P := actual_same_completion x d n S
  refine ⟨?_, incomingDiskInDivisor_isOpenEmbedding x d S.completion,
    incomingDiskPointInX_derivative_injective x d S.completion P, ?_⟩
  · have hi : ContMDiff I4 I4 ∞ (incomingInclusion x d S.completion) :=
      contMDiff_subtype_val.comp (incomingPieceDiffeomorph x d S.completion P).contMDiff
    exact hi.comp incomingDiskToBall_smooth
  · intro z
    rw [← original_physical_divisor_eq_registered]
    exact (incomingDiskInDivisor x d S.completion z).property
#print axioms actual_incoming_surface_geometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
