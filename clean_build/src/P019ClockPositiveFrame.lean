import P019ClockIncomingD7
import P019NormalIncomingCalibration
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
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

open GP031067Consumer GP041075 GP041078
open P019NormalBundle P019NormalIncomingCalibration
open TE09NormalDensity
variable (P : GP03Data x d n S hn D7)

/-- The coordinate change from the original complex native clock to a produced
positive frame of the same physical quotient. -/
def incomingFrameChange (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : physicalIncomingDisk) : ℂ ≃ₗ[ℝ] V2 :=
  (incomingNormalQuotientEquiv x d n S z).symm.trans
    ((positiveFrameCover x d n S hn D7 P).frame i
      (incomingDiskInDivisor x d S.completion z))

theorem incoming_frame_projection_square
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V4) :
    incomingFrameChange x d n S hn D7 P i z
      (incomingNormalQuotientEquiv x d n S z
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z) v)) =
      (positiveFrameCover x d n S hn D7 P).frame i
        (incomingDiskInDivisor x d S.completion z)
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z) v) := by
  exact congrArg ((positiveFrameCover x d n S hn D7 P).frame i
    (incomingDiskInDivisor x d S.completion z))
      ((incomingNormalQuotientEquiv x d n S z).symm_apply_apply _)

/-- An arbitrary GL+ frame reads the native clock by conjugation; it is not
asserted to be a complex rotation or to preserve an invented Euclidean radius. -/
def incomingPositiveFrameClock
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V2) : V2 :=
  incomingFrameChange x d n S hn D7 P i z
    (nativeComplexCover n ((incomingFrameChange x d n S hn D7 P i z).symm v))

/-- The radius is read back in the original physical complex clock. -/
def incomingPositiveFrameRadius
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V2) : ℝ :=
  ‖(incomingFrameChange x d n S hn D7 P i z).symm v‖

theorem incoming_positive_frame_native_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V2) :
    (incomingFrameChange x d n S hn D7 P i z).symm
      (incomingPositiveFrameClock x d n S hn D7 P i z v) =
      nativeComplexCover n ((incomingFrameChange x d n S hn D7 P i z).symm v) :=
  (incomingFrameChange x d n S hn D7 P i z).symm_apply_apply _

theorem incoming_positive_frame_radius_preserved
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V2) :
    incomingPositiveFrameRadius x d n S hn D7 P i z
      (incomingPositiveFrameClock x d n S hn D7 P i z v) =
      incomingPositiveFrameRadius x d n S hn D7 P i z v := by
  unfold incomingPositiveFrameRadius
  rw [incoming_positive_frame_native_readback, nativeComplexCover_norm]

/-- Actual physical projection evaluated in exactly the produced positive frame. -/
theorem incoming_actual_projection_positive_frame
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V2)
    (hw : (incomingFrameChange x d n S hn D7 P i z).symm v ∈ incomingNormalWindow z) :
    incomingFrameChange x d n S hn D7 P i z
      (incomingNormalCoordinate (incomingNativeBallMap n
        (incomingNormalPoint z ((incomingFrameChange x d n S hn D7 P i z).symm v) hw)).val) =
      incomingPositiveFrameClock x d n S hn D7 P i z v := by
  change incomingFrameChange x d n S hn D7 P i z
      (incomingNormalCoordinate (incomingNativeCover n
        (incomingNormalPoint z ((incomingFrameChange x d n S hn D7 P i z).symm v) hw).val)) = _
  rw [incomingNativeCover_normal, incomingNormalPoint_coordinate]
  rfl

/-- Literal normal-bundle transition intertwines the readouts of the same clock. -/
theorem incoming_positive_frame_transition_clock
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V2) :
    incomingPositiveFrameClock x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion z) v) =
    transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion z)
      (incomingPositiveFrameClock x d n S hn D7 P i z v) := by
  simp only [incomingPositiveFrameClock, incomingFrameChange, transition,
    TE09.LocalFrame.change, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
    LinearEquiv.toContinuousLinearEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]

/-- Exact inherited radius also agrees across the same actual transition. -/
theorem incoming_positive_frame_transition_radius
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk) (v : V2) :
    incomingPositiveFrameRadius x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion z) v) =
    incomingPositiveFrameRadius x d n S hn D7 P i z v := by
  simp only [incomingPositiveFrameRadius, incomingFrameChange, transition,
    TE09.LocalFrame.change, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
    LinearEquiv.toContinuousLinearEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]

#print axioms incoming_frame_projection_square
#print axioms incoming_actual_projection_positive_frame
#print axioms incoming_positive_frame_transition_clock
#print axioms incoming_positive_frame_transition_radius
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
