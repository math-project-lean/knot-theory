import GP041075NormalReadoutV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041075
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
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
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer
def incomingNormalQuotientEquiv (z : physicalIncomingDisk) :
    physicalNormalFiber x d n S (incomingDiskInDivisor x d S.completion z) ≃ₗ[ℝ] ℂ :=
  (Submodule.quotEquivOfEq _ _ (incomingPhysicalNormalReadout_kernel x d n S z).symm).trans
    (LinearMap.quotKerEquivOfSurjective (incomingPhysicalNormalReadout x d n S z).toLinearMap
      (incomingPhysicalNormalReadout_surjective x d n S z))

theorem incomingNormalQuotientEquiv_projection (z : physicalIncomingDisk) (v : V4) :
    incomingNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z) v) =
      incomingPhysicalNormalReadout x d n S z v := rfl

theorem incomingNormalReadout_chart (z : physicalIncomingDisk) (v : V4) :
    incomingPhysicalNormalReadout x d n S z (incomingOrdinaryTangent x d n S z v) =
      incomingNormalCoordinate v := by
  change incomingNormalCoordinate ((incomingOrdinaryTangent x d n S z).symm
    (incomingOrdinaryTangent x d n S z v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

def incomingNormalFrameLift (z : physicalIncomingDisk) (w : ℂ) : V4 :=
  incomingOrdinaryTangent x d n S z (incomingNormalEmbedding w)

theorem incomingNormalFrameLift_coordinate (z : physicalIncomingDisk) (w : ℂ) :
    incomingNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z)
        (incomingNormalFrameLift x d n S z w)) = w := by
  rw [incomingNormalQuotientEquiv_projection]
  exact (incomingNormalReadout_chart x d n S z (incomingNormalEmbedding w)).trans
    (incomingNormalCoordinate_embedding w)

theorem incomingNormalReadout_chart_smooth :
    ContMDiff ((𝓡 2).prod (𝓡 4)) 𝓘(ℝ,ℂ) ∞
      (fun q : physicalIncomingDisk × V4 => incomingPhysicalNormalReadout x d n S q.1
        (incomingOrdinaryTangent x d n S q.1 q.2)) := by
  have he : (fun q : physicalIncomingDisk × V4 => incomingPhysicalNormalReadout x d n S q.1
      (incomingOrdinaryTangent x d n S q.1 q.2)) = fun q => incomingNormalCoordinate q.2 :=
    funext (fun q => incomingNormalReadout_chart x d n S q.1 q.2)
  rw [he]
  exact incomingNormalCoordinate.contMDiff.comp contMDiff_snd

theorem incomingNormalFrameLift_chart_smooth :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) I4 ∞
      (fun q : physicalIncomingDisk × ℂ => (incomingOrdinaryTangent x d n S q.1).symm
        (incomingNormalFrameLift x d n S q.1 q.2)) := by
  have he : (fun q : physicalIncomingDisk × ℂ => (incomingOrdinaryTangent x d n S q.1).symm
      (incomingNormalFrameLift x d n S q.1 q.2)) = fun q => incomingNormalEmbedding q.2 := by
    funext q
    exact (incomingOrdinaryTangent x d n S q.1).symm_apply_apply _
  rw [he]
  exact incomingNormalEmbedding.toContinuousLinearMap.contMDiff.comp contMDiff_snd
#print axioms incomingNormalQuotientEquiv_projection
#print axioms incomingNormalFrameLift_coordinate
#print axioms incomingNormalReadout_chart_smooth
#print axioms incomingNormalFrameLift_chart_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041075
