import GP041075ActualQuotientChartV2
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
def incomingNormalWindow (z : physicalIncomingDisk) : Set ℂ :=
  {w | physicalPlaneIn z.val + incomingNormalEmbedding w ∈ incomingCapBall}

theorem incomingNormalWindow_open (z : physicalIncomingDisk) : IsOpen (incomingNormalWindow z) :=
  incomingCapBall.isOpen.preimage (continuous_const.add incomingNormalEmbedding.continuous)

theorem incomingNormalWindow_zero (z : physicalIncomingDisk) : (0 : ℂ) ∈ incomingNormalWindow z := by
  change physicalPlaneIn z.val + incomingNormalEmbedding 0 ∈ incomingCapBall
  rw [map_zero,add_zero]
  change dist (physicalPlaneIn z.val) 0 < 1
  rw [dist_zero_right,physicalPlaneIn_norm]
  simpa only [dist_zero_right] using (show dist z.val 0 < 1 from z.property)

def incomingNormalPoint (z : physicalIncomingDisk) (w : ℂ) (hw : w ∈ incomingNormalWindow z) :
    incomingCapBall := ⟨physicalPlaneIn z.val + incomingNormalEmbedding w,hw⟩

theorem incomingNormalPoint_coordinate (z : physicalIncomingDisk) (w : ℂ)
    (hw : w ∈ incomingNormalWindow z) : incomingNormalCoordinate (incomingNormalPoint z w hw).val = w := by
  have h : incomingNormalCoordinate (physicalPlaneIn z.val)=0 := by
    change physicalPlaneIn z.val ∈ incomingNormalCoordinate.toLinearMap.ker
    rw [original_normal_coordinate_kernel]
    exact ⟨z.val,rfl⟩
  change incomingNormalCoordinate (physicalPlaneIn z.val+incomingNormalEmbedding w)=w
  rw [map_add,h,incomingNormalCoordinate_embedding,zero_add]

theorem actual_same_normal_frame_clock (z : physicalIncomingDisk) (w : ℂ)
    (hw : w ∈ incomingNormalWindow z) :
    incomingNormalCoordinate ((incomingNativeBallMap n (incomingNormalPoint z w hw)).val) =
      nativeComplexCover n (incomingNormalQuotientEquiv x d n S z
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z)
          (incomingNormalFrameLift x d n S z w))) := by
  change incomingNormalCoordinate (incomingNativeCover n (incomingNormalPoint z w hw).val) = _
  rw [incomingNativeCover_normal,incomingNormalPoint_coordinate,incomingNormalFrameLift_coordinate]

#print axioms incomingNormalWindow_open
#print axioms incomingNormalWindow_zero
#print axioms incomingNormalPoint_coordinate
#print axioms actual_same_normal_frame_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041075
