import P019NativeClocks
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedClocks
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

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open GP041081 GP041082 GP041083 P019NormalBundle P019Clock

/-- The actual retained chart's quotient coordinate in precisely the same
positive normal-bundle frame used at both physical caps. -/
def retainedFrameChange
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) : ℂ ≃ₗ[ℝ] V2 :=
  (sameSFullRetainedChartQuotientEquiv x d n S C z hz).symm.trans
    ((positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z))

/-- Literal readout of the original retained normal clock and radius. -/
def retainedFrameReadout
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) : V2 ≃ₗ[ℝ] ℂ :=
  (retainedFrameChange x d n S hn D7 P i C z hz).symm

def retainedFrameRadius
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V2) : ℝ :=
  ‖retainedFrameReadout x d n S hn D7 P i C z hz v‖

theorem retained_frame_quotient_square
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V4) :
    retainedFrameChange x d n S hn D7 P i C z hz
      (retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
        ((retainedOrdinaryTangent x d n S z).symm v)) =
    (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
      (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v) := by
  rw [← sameSFullRetainedChartQuotientEquiv_actual_readback x d n S C z hz v]
  exact congrArg ((positiveFrameCover x d n S hn D7 P).frame i _)
    ((sameSFullRetainedChartQuotientEquiv x d n S C z hz).symm_apply_apply _)

/-- The vector read by the receiver is the original ordinary retained chart
normal lift transported into the same actual ambient tangent space. -/
theorem retained_actual_lift_in_positive_frame
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (w : ℂ) :
    (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
      (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z)
        (actualFullRetainedNormalLift x d n S C z w)) =
      retainedFrameChange x d n S hn D7 P i C z hz w := by
  rw [← retained_frame_quotient_square x d n S hn D7 P i C z hz]
  simp only [actualFullRetainedNormalLift, ContinuousLinearEquiv.symm_apply_apply]
  rw [actual_retained_normal_lift_readback x d S.completion C _ hz w]

theorem retained_original_clock_readout
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V4) :
    retainedFrameReadout x d n S hn D7 P i C z hz
      ((positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
        (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v)) =
      retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
        ((retainedOrdinaryTangent x d n S z).symm v) := by
  rw [← retained_frame_quotient_square x d n S hn D7 P i C z hz v]
  exact (retainedFrameChange x d n S hn D7 P i C z hz).symm_apply_apply _

theorem retained_original_radius_readout
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V4) :
    retainedFrameRadius x d n S hn D7 P i C z hz
      ((positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
        (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v)) =
      ‖retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
        ((retainedOrdinaryTangent x d n S z).symm v)‖ :=
  congrArg norm (retained_original_clock_readout x d n S hn D7 P i C z hz v)

theorem retained_positive_circle_radius
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target)
    (r : ℝ) (hr : 0 < r) (c : Circle) :
    retainedFrameRadius x d n S hn D7 P i C z hz
      (retainedFrameChange x d n S hn D7 P i C z hz (r • (c : ℂ))) = r := by
  unfold retainedFrameRadius retainedFrameReadout
  rw [LinearEquiv.symm_apply_apply, norm_smul, Circle.norm_coe, mul_one]
  exact abs_of_pos hr

/-- Both coordinates describe the same quotient vector; the physical retained
clock and its radius are therefore unchanged by the actual bundle overlap. -/
theorem retained_frame_transition_readout
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V2) :
    retainedFrameReadout x d n S hn D7 P j C z hz
      (transition x d n S hn D7 P i j (retainedInDivisor x d S.completion z) v) =
    retainedFrameReadout x d n S hn D7 P i C z hz v := by
  change (sameSFullRetainedChartQuotientEquiv x d n S C z hz)
    (((positiveFrameCover x d n S hn D7 P).frame j _).symm
      (((positiveFrameCover x d n S hn D7 P).frame j _)
        (((positiveFrameCover x d n S hn D7 P).frame i _).symm v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem retained_frame_transition_radius
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V2) :
    retainedFrameRadius x d n S hn D7 P j C z hz
      (transition x d n S hn D7 P i j (retainedInDivisor x d S.completion z) v) =
    retainedFrameRadius x d n S hn D7 P i C z hz v :=
  congrArg norm (retained_frame_transition_readout x d n S hn D7 P i j C z hz v)

/-- Changing the original retained chart reads exactly its previously proved
ordinary derivative transition, in the same positive physical frame. -/
theorem retained_actual_chart_transition
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C C' : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target)
    (hz' : Completion.surfaceMap d.disk z.val ∈ C'.chart.target) (w : ℂ) :
    retainedFrameReadout x d n S hn D7 P i C' z hz'
      (retainedFrameChange x d n S hn D7 P i C z hz w) =
    retainedChartNormalDerivative x d S.completion C' (Completion.surfaceMap d.disk z.val)
      (actualRetainedNormalLift x d S.completion C (Completion.surfaceMap d.disk z.val) w) := by
  rw [← actual_retained_transition_derivative x d n S C C' z hz hz' w]
  change (sameSFullRetainedChartQuotientEquiv x d n S C' z hz')
    (((positiveFrameCover x d n S hn D7 P).frame i _).symm
      (((positiveFrameCover x d n S hn D7 P).frame i _)
        ((sameSFullRetainedChartQuotientEquiv x d n S C z hz).symm w))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

#print axioms retained_frame_quotient_square
#print axioms retained_actual_lift_in_positive_frame
#print axioms retained_original_clock_readout
#print axioms retained_frame_transition_radius
#print axioms retained_actual_chart_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedClocks
