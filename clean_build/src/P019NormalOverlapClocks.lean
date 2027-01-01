import P019RetainedClocks
import P019ClockOutgoingPositiveFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalOverlapClocks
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


open GP041075 P019RetainedClocks P019OutgoingClockQuotient P019NormalOutgoingCalibration

/-- On an actual incoming/retained overlap, both original readouts describe
the same physical quotient vector in the very same positive bundle frame. -/
theorem incoming_retained_frame_readout
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
    (v : V4) :
    incomingFrameChange x d n S hn D7 P i a
      (incomingNormalQuotientEquiv x d n S a
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion a) v)) =
    retainedFrameChange x d n S hn D7 P i C b hb
      (retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
        ((retainedOrdinaryTangent x d n S b).symm v)) := by
  rw [incoming_frame_projection_square, retained_frame_quotient_square]
  exact congrArg (fun y => (positiveFrameCover x d n S hn D7 P).frame i y
    (physicalNormalProjection x d n S y v)) e

/-- The sign-calibrated outgoing clock and the original retained chart agree
on their literal common quotient, with the original ambient representative. -/
theorem outgoing_retained_frame_readout
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
    (v : V4) :
    outgoingFrameChange x d n S hn D7 P i a
      (outgoingPositiveQuotientEquiv x d n S hn D7 P a
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion a) v)) =
    retainedFrameChange x d n S hn D7 P i C b hb
      (retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
        ((retainedOrdinaryTangent x d n S b).symm v)) := by
  rw [outgoing_frame_projection_square, retained_frame_quotient_square]
  exact congrArg (fun y => (positiveFrameCover x d n S hn D7 P).frame i y
    (physicalNormalProjection x d n S y v)) e

/-- The incoming-to-retained coordinate change is the actual retained normal
derivative evaluated on the actual incoming ordinary normal lift. -/
theorem incoming_retained_lift_derivative
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    retainedFrameReadout x d n S hn D7 P i C b hb
      (incomingFrameChange x d n S hn D7 P i a w) =
    retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
      ((retainedOrdinaryTangent x d n S b).symm (incomingNormalFrameLift x d n S a w)) := by
  have h := incoming_retained_frame_readout x d n S hn D7 P i C a b hb e
    (incomingNormalFrameLift x d n S a w)
  rw [incomingNormalFrameLift_coordinate] at h
  unfold retainedFrameReadout
  rw [h]
  exact (retainedFrameChange x d n S hn D7 P i C b hb).symm_apply_apply _

/-- The outgoing-to-retained coordinate change reads the actual ordinary
cap differential, with its measured simultaneous conjugation correction. -/
theorem outgoing_retained_lift_derivative
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    retainedFrameReadout x d n S hn D7 P i C b hb
      (outgoingFrameChange x d n S hn D7 P i a w) =
    retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
      ((retainedOrdinaryTangent x d n S b).symm
        (outgoingPositiveFrameLift x d n S hn D7 P a w)) := by
  have h := outgoing_retained_frame_readout x d n S hn D7 P i C a b hb e
    (outgoingPositiveFrameLift x d n S hn D7 P a w)
  rw [outgoingPositiveFrameLift_coordinate] at h
  unfold retainedFrameReadout
  rw [h]
  exact (retainedFrameChange x d n S hn D7 P i C b hb).symm_apply_apply _

/-- Conversely, the incoming readout of an actual retained normal lift is
precisely the inverse coordinate change through the common positive frame. -/
theorem incoming_of_actual_retained_lift
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    incomingNormalQuotientEquiv x d n S a
      (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion a)
        (actualFullRetainedNormalLift x d n S C b w)) =
    (incomingFrameChange x d n S hn D7 P i a).symm
      (retainedFrameChange x d n S hn D7 P i C b hb w) := by
  apply (incomingFrameChange x d n S hn D7 P i a).injective
  rw [incoming_frame_projection_square, LinearEquiv.apply_symm_apply]
  calc
    _ = (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion b)
          (physicalNormalProjection x d n S (retainedInDivisor x d S.completion b)
            (actualFullRetainedNormalLift x d n S C b w)) :=
      congrArg (fun y => (positiveFrameCover x d n S hn D7 P).frame i y
        (physicalNormalProjection x d n S y (actualFullRetainedNormalLift x d n S C b w))) e
    _ = _ := retained_actual_lift_in_positive_frame x d n S hn D7 P i C b hb w

theorem outgoing_of_actual_retained_lift
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    outgoingPositiveQuotientEquiv x d n S hn D7 P a
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion a)
        (actualFullRetainedNormalLift x d n S C b w)) =
    (outgoingFrameChange x d n S hn D7 P i a).symm
      (retainedFrameChange x d n S hn D7 P i C b hb w) := by
  apply (outgoingFrameChange x d n S hn D7 P i a).injective
  rw [outgoing_frame_projection_square, LinearEquiv.apply_symm_apply]
  calc
    _ = (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion b)
          (physicalNormalProjection x d n S (retainedInDivisor x d S.completion b)
            (actualFullRetainedNormalLift x d n S C b w)) :=
      congrArg (fun y => (positiveFrameCover x d n S hn D7 P).frame i y
        (physicalNormalProjection x d n S y (actualFullRetainedNormalLift x d n S C b w))) e
    _ = _ := retained_actual_lift_in_positive_frame x d n S hn D7 P i C b hb w

/-- The retained radius is read in its own original coordinate. No arbitrary
real GL+ change of frame is asserted to preserve a complex Euclidean norm. -/
theorem incoming_retained_radius_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    retainedFrameRadius x d n S hn D7 P i C b hb
      (incomingFrameChange x d n S hn D7 P i a w) =
    ‖retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
      ((retainedOrdinaryTangent x d n S b).symm (incomingNormalFrameLift x d n S a w))‖ :=
  congrArg norm (incoming_retained_lift_derivative x d n S hn D7 P i C a b hb e w)

theorem outgoing_retained_radius_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    retainedFrameRadius x d n S hn D7 P i C b hb
      (outgoingFrameChange x d n S hn D7 P i a w) =
    ‖retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
      ((retainedOrdinaryTangent x d n S b).symm
        (outgoingPositiveFrameLift x d n S hn D7 P a w))‖ :=
  congrArg norm (outgoing_retained_lift_derivative x d n S hn D7 P i C a b hb e w)

/-- The original incoming radius of an actual retained lift is recovered by
the native inverse coordinate, rather than by the norm in a bundle frame. -/
theorem incoming_radius_of_actual_retained_lift
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    incomingPositiveFrameRadius x d n S hn D7 P i a
      (retainedFrameChange x d n S hn D7 P i C b hb w) =
    ‖incomingNormalQuotientEquiv x d n S a
      (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion a)
        (actualFullRetainedNormalLift x d n S C b w))‖ :=
  (congrArg norm (incoming_of_actual_retained_lift x d n S hn D7 P i C a b hb e w)).symm

theorem outgoing_radius_of_actual_retained_lift
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (C : AdaptedNormalChart S.completion)
    (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
    (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
    (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
    (w : ℂ) :
    outgoingPositiveFrameRadius x d n S hn D7 P i a
      (retainedFrameChange x d n S hn D7 P i C b hb w) =
    ‖outgoingPositiveQuotientEquiv x d n S hn D7 P a
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion a)
        (actualFullRetainedNormalLift x d n S C b w))‖ :=
  (congrArg norm (outgoing_of_actual_retained_lift x d n S hn D7 P i C a b hb e w)).symm

/-- Fixed receiver fields for the actual incoming/retained and outgoing/retained
normal-quotient overlap, its ordinary derivative transitions, and original
inverse-coordinate radius readouts. -/
structure NormalOverlapData : Prop where
  incoming_retained_frame_readout
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
      (v : V4) :
      incomingFrameChange x d n S hn D7 P i a
        (incomingNormalQuotientEquiv x d n S a
          (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion a) v)) =
      retainedFrameChange x d n S hn D7 P i C b hb
        (retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
          ((retainedOrdinaryTangent x d n S b).symm v))
  outgoing_retained_frame_readout
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
      (v : V4) :
      outgoingFrameChange x d n S hn D7 P i a
        (outgoingPositiveQuotientEquiv x d n S hn D7 P a
          (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion a) v)) =
      retainedFrameChange x d n S hn D7 P i C b hb
        (retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
          ((retainedOrdinaryTangent x d n S b).symm v))
  incoming_retained_lift_derivative
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      retainedFrameReadout x d n S hn D7 P i C b hb
        (incomingFrameChange x d n S hn D7 P i a w) =
      retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
        ((retainedOrdinaryTangent x d n S b).symm (incomingNormalFrameLift x d n S a w))
  outgoing_retained_lift_derivative
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      retainedFrameReadout x d n S hn D7 P i C b hb
        (outgoingFrameChange x d n S hn D7 P i a w) =
      retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
        ((retainedOrdinaryTangent x d n S b).symm
          (outgoingPositiveFrameLift x d n S hn D7 P a w))
  incoming_of_actual_retained_lift
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      incomingNormalQuotientEquiv x d n S a
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion a)
          (actualFullRetainedNormalLift x d n S C b w)) =
      (incomingFrameChange x d n S hn D7 P i a).symm
        (retainedFrameChange x d n S hn D7 P i C b hb w)
  outgoing_of_actual_retained_lift
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      outgoingPositiveQuotientEquiv x d n S hn D7 P a
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion a)
          (actualFullRetainedNormalLift x d n S C b w)) =
      (outgoingFrameChange x d n S hn D7 P i a).symm
        (retainedFrameChange x d n S hn D7 P i C b hb w)
  incoming_retained_radius_readback
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      retainedFrameRadius x d n S hn D7 P i C b hb
        (incomingFrameChange x d n S hn D7 P i a w) =
      ‖retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
        ((retainedOrdinaryTangent x d n S b).symm (incomingNormalFrameLift x d n S a w))‖
  outgoing_retained_radius_readback
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      retainedFrameRadius x d n S hn D7 P i C b hb
        (outgoingFrameChange x d n S hn D7 P i a w) =
      ‖retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk b.val)
        ((retainedOrdinaryTangent x d n S b).symm
          (outgoingPositiveFrameLift x d n S hn D7 P a w))‖
  incoming_radius_of_actual_retained_lift
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : physicalIncomingDisk) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : incomingDiskInDivisor x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      incomingPositiveFrameRadius x d n S hn D7 P i a
        (retainedFrameChange x d n S hn D7 P i C b hb w) =
      ‖incomingNormalQuotientEquiv x d n S a
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion a)
          (actualFullRetainedNormalLift x d n S C b w))‖
  outgoing_radius_of_actual_retained_lift
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion)
      (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d S.completion)
      (hb : Completion.surfaceMap d.disk b.val ∈ C.chart.target)
      (e : pushedOutgoingToFull x d S.completion a = retainedInDivisor x d S.completion b)
      (w : ℂ) :
      outgoingPositiveFrameRadius x d n S hn D7 P i a
        (retainedFrameChange x d n S hn D7 P i C b hb w) =
      ‖outgoingPositiveQuotientEquiv x d n S hn D7 P a
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion a)
          (actualFullRetainedNormalLift x d n S C b w))‖

def actualNormalOverlapData : NormalOverlapData x d n S hn D7 P where
  incoming_retained_frame_readout := incoming_retained_frame_readout x d n S hn D7 P
  outgoing_retained_frame_readout := outgoing_retained_frame_readout x d n S hn D7 P
  incoming_retained_lift_derivative := incoming_retained_lift_derivative x d n S hn D7 P
  outgoing_retained_lift_derivative := outgoing_retained_lift_derivative x d n S hn D7 P
  incoming_of_actual_retained_lift := incoming_of_actual_retained_lift x d n S hn D7 P
  outgoing_of_actual_retained_lift := outgoing_of_actual_retained_lift x d n S hn D7 P
  incoming_retained_radius_readback := incoming_retained_radius_readback x d n S hn D7 P
  outgoing_retained_radius_readback := outgoing_retained_radius_readback x d n S hn D7 P
  incoming_radius_of_actual_retained_lift := incoming_radius_of_actual_retained_lift x d n S hn D7 P
  outgoing_radius_of_actual_retained_lift := outgoing_radius_of_actual_retained_lift x d n S hn D7 P

#print axioms actualNormalOverlapData

#print axioms incoming_retained_frame_readout
#print axioms outgoing_retained_frame_readout
#print axioms incoming_retained_lift_derivative
#print axioms outgoing_retained_lift_derivative
#print axioms incoming_of_actual_retained_lift
#print axioms outgoing_of_actual_retained_lift
#print axioms incoming_radius_of_actual_retained_lift
#print axioms outgoing_radius_of_actual_retained_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalOverlapClocks
