import GP031067Joint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031067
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

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
def ClosedSurfaceLaw (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) : Prop :=
  let G := S.completion
  letI := actualAmbientTopology x d G
  letI := originalSigmaChartedSpace x d G
  letI := GP031066SharedAtlas.actualPieceChartedSpace x d G
  CompactSpace (OriginalSigma x d G) ∧ IsManifold I2 ∞ (OriginalSigma x d G) ∧
  ContMDiff I2 I4 ∞ (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) ∧
  IsEmbedding (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) ∧
  (∀y : OriginalSigma x d G,
    Injective (mfderiv I2 I4 (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) y)) ∧
  range (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G) = actualTwoCapDivisor x d G ∧
  IsOpenQuotientMap (fullSurfaceProjection x d G) ∧ Surjective (surfacePiecePoint x d G)

theorem actual_closed_surface_law (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    ClosedSurfaceLaw x d n S := by
  obtain ⟨hc,hm,hs,he,hr,_⟩ := GP031053.actual_original_compact_smooth_surface x d n S
  refine ⟨hc,hm,hs,he,hr,?_,fullSurfaceProjection_open_quotient x d S.completion,
    surfacePiecePoint_surjective x d S.completion⟩
  rw [Subtype.range_coe_subtype]
  exact original_physical_divisor_eq_registered x d S.completion
#print axioms actual_closed_surface_law
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031067
