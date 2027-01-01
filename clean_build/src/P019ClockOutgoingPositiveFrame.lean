import P019NormalOutgoingCalibration
import P019OutgoingClock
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

open P019OutgoingClock P019OutgoingClockQuotient P019NormalOutgoingCalibration
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Exact change from the calibrated positive original outgoing normal quotient
coordinate to the produced positive bundle frame. -/
def outgoingFrameChange (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) : ℂ ≃ₗ[ℝ] V2 :=
  (outgoingPositiveQuotientEquiv x d n S hn D7 P z).symm.trans
    ((positiveFrameCover x d n S hn D7 P).frame i
      (pushedOutgoingToFull x d S.completion z))

theorem outgoing_frame_projection_square
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V4) :
    outgoingFrameChange x d n S hn D7 P i z
      (outgoingPositiveQuotientEquiv x d n S hn D7 P z
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v)) =
      (positiveFrameCover x d n S hn D7 P).frame i
        (pushedOutgoingToFull x d S.completion z)
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v) := by
  exact congrArg ((positiveFrameCover x d n S hn D7 P).frame i
    (pushedOutgoingToFull x d S.completion z))
      ((outgoingPositiveQuotientEquiv x d n S hn D7 P z).symm_apply_apply _)

def outgoingPositiveFrameClock
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2) : V2 :=
  outgoingFrameChange x d n S hn D7 P i z
    (nativeComplexCover n ((outgoingFrameChange x d n S hn D7 P i z).symm v))

def outgoingPositiveFrameRadius
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2) : ℝ :=
  ‖(outgoingFrameChange x d n S hn D7 P i z).symm v‖

theorem outgoing_positive_frame_native_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2) :
    (outgoingFrameChange x d n S hn D7 P i z).symm
      (outgoingPositiveFrameClock x d n S hn D7 P i z v) =
      nativeComplexCover n ((outgoingFrameChange x d n S hn D7 P i z).symm v) :=
  (outgoingFrameChange x d n S hn D7 P i z).symm_apply_apply _

theorem outgoing_positive_frame_radius_preserved
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2) :
    outgoingPositiveFrameRadius x d n S hn D7 P i z
      (outgoingPositiveFrameClock x d n S hn D7 P i z v) =
      outgoingPositiveFrameRadius x d n S hn D7 P i z v := by
  unfold outgoingPositiveFrameRadius
  rw [outgoing_positive_frame_native_readback, nativeComplexCover_norm]

theorem outgoing_positive_frame_transition_clock
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2) :
    outgoingPositiveFrameClock x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion z) v) =
    transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion z)
      (outgoingPositiveFrameClock x d n S hn D7 P i z v) := by
  simp only [outgoingPositiveFrameClock, outgoingFrameChange, transition,
    TE09.LocalFrame.change, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
    LinearEquiv.toContinuousLinearEquiv, ContinuousLinearEquiv.coe_mk,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

theorem outgoing_positive_frame_transition_radius
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2) :
    outgoingPositiveFrameRadius x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion z) v) =
    outgoingPositiveFrameRadius x d n S hn D7 P i z v := by
  simp only [outgoingPositiveFrameRadius, outgoingFrameChange, transition,
    TE09.LocalFrame.change, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
    LinearEquiv.toContinuousLinearEquiv, ContinuousLinearEquiv.coe_mk,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

/-- The original physical tube clock, read in the calibrated positive quotient
coordinate at exactly its original base. -/
def outgoingPositivePhysicalClock (z : outgoingParameterOpen x d)
    (p : CapSurface x) (y : capSmoothLocalTubeImage x d p) : ℂ :=
  nativeCorrection (outgoingConjugate x d n S hn D7 P z) (physicalClock x d p y)

/-- A point of the literal original cap source chart, with the sole simultaneous
source/target conjugation required by its measured tangent-first orientation. -/
def outgoingPositiveNormalParameter (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (w : ℂ)
    (hw : ‖w‖ < capLocalNativeRadius x d) : CapFullChartDomain x d p :=
  (⟨z.val, hz⟩,
    ⟨Complex.orthonormalBasisOneI.repr
      (nativeCorrection (outgoingConjugate x d n S hn D7 P z) w), by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map, nativeCorrection_norm]
      exact hw⟩)

theorem outgoing_positive_parameter_normal (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (w : ℂ)
    (hw : ‖w‖ < capLocalNativeRadius x d) :
    normalComplexCLM (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw).2.val =
      nativeCorrection (outgoingConjugate x d n S hn D7 P z) w := by
  change Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr _) = _
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- The actual branched cap projection in the same positive normal coordinate;
no derivative of the branched normal projection at the axis is used. -/
theorem outgoing_actual_positive_clock (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (w : ℂ)
    (hw : ‖w‖ < capLocalNativeRadius x d) :
    outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw)) =
      nativeComplexCover n w := by
  unfold outgoingPositivePhysicalClock
  rw [original_cap_projection_clock, outgoing_positive_parameter_normal, nativeCorrection_clock]

/-- The actual cap projection transported into the produced normal bundle frame. -/
theorem outgoing_actual_projection_positive_frame
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (v : V2)
    (hw : ‖(outgoingFrameChange x d n S hn D7 P i z).symm v‖ < capLocalNativeRadius x d) :
    outgoingFrameChange x d n S hn D7 P i z
      (outgoingPositivePhysicalClock x d n S hn D7 P z p
        (projectionInTube x d n p (outgoingPositiveNormalParameter x d n S hn D7 P p z hz
          ((outgoingFrameChange x d n S hn D7 P i z).symm v) hw))) =
      outgoingPositiveFrameClock x d n S hn D7 P i z v := by
  rw [outgoing_actual_positive_clock]
  rfl

theorem outgoing_positive_circle_window (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    ‖r • (c : ℂ)‖ < capLocalNativeRadius x d := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
  exact hR

def outgoingPositiveCircleParameter (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) : CapFullChartDomain x d p :=
  outgoingPositiveNormalParameter x d n S hn D7 P p z hz (r • (c : ℂ))
    (outgoing_positive_circle_window x d r hr hR c)

theorem outgoing_actual_positive_circle (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p
        (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c)) =
      r • (nativeCircleMap n c : ℂ) := by
  rw [outgoingPositiveCircleParameter, outgoing_actual_positive_clock]
  exact native_positive_radius_circle n r hr c

theorem outgoing_actual_positive_radius (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    ‖outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p
        (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c))‖ = r := by
  rw [outgoing_actual_positive_circle, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Circle.norm_coe, mul_one]

#print axioms outgoing_frame_projection_square
#print axioms outgoing_positive_frame_transition_clock
#print axioms outgoing_actual_positive_clock
#print axioms outgoing_actual_positive_circle
#print axioms outgoing_actual_positive_radius
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
