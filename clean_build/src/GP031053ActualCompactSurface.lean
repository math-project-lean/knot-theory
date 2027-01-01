import GP031053QuotientCompact
import GP031052ActualSurfaceConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

theorem originalSigma_compact : CompactSpace (OriginalSigma x d G) := by
  let := actualQuotient_compact x d G
  exact isCompact_iff_compactSpace.mp (literalPhysicalDivisor_closed x d G).isCompact

theorem actual_original_compact_smooth_surface
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    let G := S.completion
    letI := originalSigmaChartedSpace x d G
    letI := actualPieceChartedSpace x d G
    CompactSpace (OriginalSigma x d G) ∧
    IsManifold I2 ∞ (OriginalSigma x d G) ∧
    ContMDiff I2 I4 ∞ (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) ∧
    IsEmbedding (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) ∧
    (∀ y : OriginalSigma x d G,
      Injective (mfderiv I2 I4 (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) y)) ∧
    (∀ y : OriginalSigma x d G, y.val ∈ actualTwoCapDivisor x d G) := by
  exact ⟨originalSigma_compact x d S.completion,
    actual_original_smooth_surface_and_rank x d n S⟩
#print axioms originalSigma_compact
#print axioms actual_original_compact_smooth_surface
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
