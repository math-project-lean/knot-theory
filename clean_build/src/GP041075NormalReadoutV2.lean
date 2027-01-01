import GP041075IncomingTangentV2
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
theorem original_normal_coordinate_kernel :
    incomingNormalCoordinate.toLinearMap.ker = physicalPlaneIn.toLinearMap.range := by
  ext v
  change incomingNormalCoordinate v = 0 ↔ ∃ w, physicalPlaneIn w = v
  rw [incomingNormalCoordinate_zero_iff]
  constructor
  · intro h; exact ⟨physicalPlaneOut v,physicalPlaneIn_out v h.1 h.2⟩
  · rintro ⟨w,rfl⟩; constructor <;> rfl

def incomingPhysicalNormalReadout (z : physicalIncomingDisk) : V4 →L[ℝ] ℂ :=
  incomingNormalCoordinate.comp (incomingOrdinaryTangent x d n S z).symm.toContinuousLinearMap

theorem incomingPhysicalNormalReadout_kernel (z : physicalIncomingDisk) :
    (incomingPhysicalNormalReadout x d n S z).toLinearMap.ker =
      actualTangentPlane x d n S (incomingDiskInDivisor x d S.completion z) := by
  rw [actual_incoming_tangent_plane]
  ext v
  change incomingNormalCoordinate ((incomingOrdinaryTangent x d n S z).symm v)=0 ↔
    ∃ w, incomingOrdinaryTangent x d n S z (physicalPlaneIn w)=v
  change (incomingOrdinaryTangent x d n S z).symm v ∈ incomingNormalCoordinate.toLinearMap.ker ↔ _
  rw [original_normal_coordinate_kernel]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    exact (congrArg (incomingOrdinaryTangent x d n S z) hw).trans
      ((incomingOrdinaryTangent x d n S z).apply_symm_apply v)
  · rintro ⟨w,rfl⟩
    exact ⟨w,((incomingOrdinaryTangent x d n S z).symm_apply_apply (physicalPlaneIn w)).symm⟩

theorem incomingPhysicalNormalReadout_surjective (z : physicalIncomingDisk) :
    Surjective (incomingPhysicalNormalReadout x d n S z) := by
  intro w
  refine ⟨incomingOrdinaryTangent x d n S z (incomingNormalEmbedding w),?_⟩
  change incomingNormalCoordinate ((incomingOrdinaryTangent x d n S z).symm
    (incomingOrdinaryTangent x d n S z (incomingNormalEmbedding w))) = w
  rw [ContinuousLinearEquiv.symm_apply_apply,incomingNormalCoordinate_embedding]

#print axioms incomingPhysicalNormalReadout_kernel
#print axioms incomingPhysicalNormalReadout_surjective
#check LinearMap.quotKerEquivOfSurjective
#check Submodule.quotEquivOfEq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041075
