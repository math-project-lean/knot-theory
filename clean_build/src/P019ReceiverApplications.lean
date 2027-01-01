import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP04
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP04Receivers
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


open GP041075
open P019NormalBundle P019NormalReceivers P019Clock P019OutgoingClock
open P019NormalOutgoingCalibration P019RetainedClocks P019RetainedNative
open P019RetainedFixedBase
open SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open KnotHolonomy.Topology.CircleFundamentalGroup

namespace NE01
/-- NE01's exact receiving boundary, before its own auxiliary metric and tube. -/
structure Input : Prop where
  normal : P019NormalData.NormalData x d n S hn D7 P
  incoming : IncomingClockData x d n S hn D7 P
  outgoing : OutgoingClockData x d n S hn D7 P
  retained : P019RetainedData.RetainedClockData x d n S hn D7 P
  coverage : D7ClockCoverageData x d n S hn D7 P
  mixed : P019MixedArrowClocks.MixedArrowClockData x d n S hn D7 P
  selected : SelectedNativeClockData x d n S hn D7 P

def receive (D : GP04Data x d n S hn D7 P) : Input x d n S hn D7 P :=
  ⟨D.normal,D.incoming,D.outgoing,D.retained,D.coverage,D.mixed,D.selected⟩

/-- The receiving code constructs its actual quotient port using the delivered
exactness and rank proofs. The vector space is the original quotient. -/
def quotientPort (R : Input x d n S hn D7 P) : NormalPort x d n S where
  quotient := physicalNormalProjection x d n S
  quotient_original := rfl
  quotient_exact := R.normal.projection_exact
  rank_two := R.normal.fiber_rank_two

def quotient (R : Input x d n S hn D7 P) (y : OriginalSigma x d S.completion) :
    V4 →ₗ[ℝ] physicalNormalFiber x d n S y := (quotientPort x d n S hn D7 P R).quotient y

theorem quotient_is_original (R : Input x d n S hn D7 P)
    (y : OriginalSigma x d S.completion) (v : V4) :
    quotient x d n S hn D7 P R y v = (actualTangentPlane x d n S y).mkQ v := rfl

theorem quotient_exact_rank (R : Input x d n S hn D7 P)
    (y : OriginalSigma x d S.completion) :
    (quotient x d n S hn D7 P R y).ker =
      (mfderiv I2 I4 (Subtype.val : OriginalSigma x d S.completion →
        ActualTwoCapAttachment x d S.completion) y).toLinearMap.range ∧
    Surjective (quotient x d n S hn D7 P R y) ∧
    Module.finrank ℝ (physicalNormalFiber x d n S y) = 2 :=
  ⟨(R.normal.projection_exact y).1,(R.normal.projection_exact y).2,R.normal.fiber_rank_two y⟩

theorem smooth_bundle (R : Input x d n S hn D7 P) :
    letI := totalSpaceTopology x d n S hn D7 P
    letI := (prebundle x d n S hn D7 P).toFiberBundle
    letI := (prebundle x d n S hn D7 P).toVectorBundle
    ContMDiffVectorBundle ∞ V2 (Fiber x d n S) I2 := R.normal.smooth_vector_bundle

theorem incoming_actual_degree (R : Input x d n S hn D7 P)
    (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hw : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z) :
    circlePi1EquivInt
      (FundamentalGroup.mapOfEq (actualIncomingCircleMap n z r hr hw)
        (actualIncomingCircleMap_one n z r hr hw) positiveClass) =
      Multiplicative.ofAdd (n : ℤ) := R.incoming.degree z r hr hw

theorem outgoing_actual_degree (R : Input x d n S hn D7 P)
    (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) :
    circlePi1EquivInt
      (FundamentalGroup.mapOfEq
        (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR)
        (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr hR) positiveClass) =
      Multiplicative.ofAdd (n : ℤ) := R.outgoing.degree_n p z hz r hr hR
/-- Invoke the delivered physical-circle existence laws, including the actual
cap-ball bounds, non-axis target, degree n, and original D7 representatives. -/
def physicalIncomingCircles (R : Input x d n S hn D7 P) := R.coverage.incoming_whole_circle
def physicalOutgoingCircles (R : Input x d n S hn D7 P) := R.coverage.outgoing_whole_circle

/-- Read the full circle and degree of the literal selected D7 projection. -/
theorem selectedIncomingClock (R : Input x d n S hn D7 P) (z : physicalIncomingDisk) :
    IncomingSelectedNativeClock x d n S hn D7 z := R.selected.incoming z

theorem selectedOutgoingClock (R : Input x d n S hn D7 P)
    (z : outgoingParameterOpen x d) :
    OutgoingSelectedNativeClock x d n S hn D7 P z := R.selected.outgoing z
end NE01

namespace NE02
/-- NE02 reads the identical section bundle and tangent-first sign convention. -/
structure Input : Prop where
  normal : P019NormalData.NormalData x d n S hn D7 P

def receive (D : GP04Data x d n S hn D7 P) : Input x d n S hn D7 P := ⟨D.normal⟩

def sectionGraph (_R : Input x d n S hn D7 P)
    (s : NormalSection x d n S) (y : OriginalSigma x d S.completion) :
    Bundle.TotalSpace V2 (physicalNormalFiber x d n S) := ⟨y,s y⟩

def pushOffDirection (_R : Input x d n S hn D7 P)
    (s : NormalSection x d n S) (epsilon : ℝ) : NormalSection x d n S :=
  fun y => epsilon • s y

theorem actual_section_graph (R : Input x d n S hn D7 P)
    (s : NormalSection x d n S) (y : OriginalSigma x d S.completion) :
    (sectionGraph x d n S hn D7 P R s y).proj = y ∧
    (sectionGraph x d n S hn D7 P R s y).2 = s y := ⟨rfl,rfl⟩

theorem positive_pushOff_direction (R : Input x d n S hn D7 P)
    (s : NormalSection x d n S) (epsilon : ℝ) (he : 0 < epsilon)
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) :
    (positiveFrameCover x d n S hn D7 P).frame i y
      (pushOffDirection x d n S hn D7 P R s epsilon y) =
      epsilon • (positiveFrameCover x d n S hn D7 P).frame i y (s y) ∧
    (pushOffDirection x d n S hn D7 P R s epsilon y = 0 ↔ s y = 0) := by
  constructor
  · exact ((positiveFrameCover x d n S hn D7 P).frame i y).map_smul epsilon (s y)
  · change epsilon • s y = 0 ↔ s y = 0
    simp only [smul_eq_zero, ne_of_gt he, false_or]

theorem tangent_first_direction_sign (R : Input x d n S hn D7 P)
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (b : Module.Basis (Fin 2) ℝ V2)
    (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
    positiveQuotientFrame x d S.completion y.val
      (adaptedBasis x d n S hn D7 P y b
        (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y))) :=
  R.normal.tangent_first_physical_orientation i y hy b hb
end NE02

namespace PH08
/-- PH08 receives the physical frames and original clock/radius laws. Its theta,
orthonormalization, connection equation and curvature calculation follow later. -/
structure Input : Prop where
  normal : P019NormalData.NormalData x d n S hn D7 P
  incoming : IncomingClockData x d n S hn D7 P
  outgoing : OutgoingClockData x d n S hn D7 P
  retained : P019RetainedData.RetainedClockData x d n S hn D7 P
  coverage : D7ClockCoverageData x d n S hn D7 P
  overlap : P019NormalOverlapClocks.NormalOverlapData x d n S hn D7 P
  mixed : P019MixedArrowClocks.MixedArrowClockData x d n S hn D7 P
  selected : SelectedNativeClockData x d n S hn D7 P

def receive (D : GP04Data x d n S hn D7 P) : Input x d n S hn D7 P :=
  ⟨D.normal,D.incoming,D.outgoing,D.retained,D.coverage,D.overlap,D.mixed,D.selected⟩

def normalTransition (_R : Input x d n S hn D7 P)
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) : V2 ≃L[ℝ] V2 :=
  P019NormalBundle.transition x d n S hn D7 P i j y

theorem transition_smooth_positive (R : Input x d n S hn D7 P)
    (i j : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn I2 𝓘(ℝ,V2 →L[ℝ] V2) ∞
      (fun y => (normalTransition x d n S hn D7 P R i j y : V2 →L[ℝ] V2))
      ((positiveFrameCover x d n S hn D7 P).source i ∩
        (positiveFrameCover x d n S hn D7 P).source j) ∧
    ∀ y ∈ (positiveFrameCover x d n S hn D7 P).source i,
      y ∈ (positiveFrameCover x d n S hn D7 P).source j →
      0 < (normalTransition x d n S hn D7 P R i j y : V2 →L[ℝ] V2).det :=
  ⟨R.normal.transition_smooth i j,R.normal.transition_positive i j⟩

theorem incoming_transition_clock_radius (R : Input x d n S hn D7 P)
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (z : physicalIncomingDisk) (v : V2) :
    incomingPositiveFrameClock x d n S hn D7 P j z
      (normalTransition x d n S hn D7 P R i j (incomingDiskInDivisor x d S.completion z) v) =
      normalTransition x d n S hn D7 P R i j (incomingDiskInDivisor x d S.completion z)
        (incomingPositiveFrameClock x d n S hn D7 P i z v) ∧
    incomingPositiveFrameRadius x d n S hn D7 P j z
      (normalTransition x d n S hn D7 P R i j (incomingDiskInDivisor x d S.completion z) v) =
      incomingPositiveFrameRadius x d n S hn D7 P i z v :=
  ⟨R.incoming.frame_clock i j z v,R.incoming.frame_radius i j z v⟩

theorem outgoing_transition_clock_radius (R : Input x d n S hn D7 P)
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2) :
    outgoingPositiveFrameClock x d n S hn D7 P j z
      (normalTransition x d n S hn D7 P R i j (pushedOutgoingToFull x d S.completion z) v) =
      normalTransition x d n S hn D7 P R i j (pushedOutgoingToFull x d S.completion z)
        (outgoingPositiveFrameClock x d n S hn D7 P i z v) ∧
    outgoingPositiveFrameRadius x d n S hn D7 P j z
      (normalTransition x d n S hn D7 P R i j (pushedOutgoingToFull x d S.completion z) v) =
      outgoingPositiveFrameRadius x d n S hn D7 P i z v :=
  ⟨R.outgoing.frame_clock_transition i j z v,R.outgoing.frame_radius_transition i j z v⟩

/-- The receiver calls the actual retained quotient readout with the delivered
certificate. It does not infer a theta correction or a connection equation. -/
def retainedReadoutLaw (R : Input x d n S hn D7 P) :=
  R.retained.retained_original_clock_readout

def capRetainedReadoutLaw (R : Input x d n S hn D7 P) :=
  R.overlap.outgoing_retained_frame_readout

def incomingRetainedReadoutLaw (R : Input x d n S hn D7 P) :=
  R.overlap.incoming_retained_frame_readout

/-- Concrete original physical readouts on a supplied D7 arrow. These include
the actual source/target domains, clock, original radius, phase and sign. -/
def incomingArrowReadout (R : Input x d n S hn D7 P) :=
  R.mixed.incoming_actual_arrow_transport

def outgoingArrowReadout (R : Input x d n S hn D7 P) :=
  R.mixed.outgoing_actual_arrow_transport

def retainedArrowReadout (R : Input x d n S hn D7 P) :=
  R.mixed.retained_actual_arrow_transport

def incomingRetainedArrow (R : Input x d n S hn D7 P) :=
  R.mixed.incoming_retained_actual_arrow_overlap

def outgoingRetainedArrow (R : Input x d n S hn D7 P) :=
  R.mixed.outgoing_retained_actual_arrow_overlap

def retainedIncomingArrow (R : Input x d n S hn D7 P) :=
  R.mixed.retained_incoming_actual_arrow_overlap

def retainedOutgoingArrow (R : Input x d n S hn D7 P) :=
  R.mixed.retained_outgoing_actual_arrow_overlap

def retainedFixedBaseClock (R : Input x d n S hn D7 P) :=
  R.retained.retained_fixed_base_positive_frame

def retainedWholeCircle (R : Input x d n S hn D7 P) :=
  R.retained.retained_actual_circle_clock

theorem selectedIncomingClock (R : Input x d n S hn D7 P) (z : physicalIncomingDisk) :
    IncomingSelectedNativeClock x d n S hn D7 z := R.selected.incoming z

theorem selectedOutgoingClock (R : Input x d n S hn D7 P)
    (z : outgoingParameterOpen x d) :
    OutgoingSelectedNativeClock x d n S hn D7 P z := R.selected.outgoing z
end PH08

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
include P g D5

/-- NE01 calls the actual selected incoming source-circle certificate. -/
theorem actual_NE01_selected_incoming_call (z : physicalIncomingDisk) :
    IncomingSelectedNativeClock x d n S hn D7 z :=
  NE01.selectedIncomingClock x d n S hn D7 P
    (NE01.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) z

/-- NE01 calls the actual selected outgoing source-circle certificate. -/
theorem actual_NE01_selected_outgoing_call (z : outgoingParameterOpen x d) :
    OutgoingSelectedNativeClock x d n S hn D7 P z :=
  NE01.selectedOutgoingClock x d n S hn D7 P
    (NE01.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) z

/-- PH08 calls the same selected incoming projection and its actual degree. -/
theorem actual_PH08_selected_incoming_call (z : physicalIncomingDisk) :
    IncomingSelectedNativeClock x d n S hn D7 z :=
  PH08.selectedIncomingClock x d n S hn D7 P
    (PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) z

/-- PH08 calls the same selected outgoing projection and its actual degree. -/
theorem actual_PH08_selected_outgoing_call (z : outgoingParameterOpen x d) :
    OutgoingSelectedNativeClock x d n S hn D7 P z :=
  PH08.selectedOutgoingClock x d n S hn D7 P
    (PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) z

/-- Actual applications of all three fixed receiving boundaries to the same
GP04 result, with no new hypothesis or independently chosen geometry. -/
theorem actual_applications :
    NE01.Input x d n S hn D7 P ∧ NE02.Input x d n S hn D7 P ∧ PH08.Input x d n S hn D7 P :=
  ⟨NE01.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5),
    NE02.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5),
    PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)⟩

/-- NE01 actually evaluates the received original quotient. -/
theorem actual_NE01_call (y : OriginalSigma x d S.completion) (v : V4) :
    NE01.quotient x d n S hn D7 P
      (NE01.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) y v =
      (actualTangentPlane x d n S y).mkQ v := rfl

/-- NE02 actually forms the graph of a section of that identical quotient. -/
theorem actual_NE02_call (s : NormalSection x d n S) (y : OriginalSigma x d S.completion) :
    NE02.sectionGraph x d n S hn D7 P
      (NE02.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) s y = ⟨y,s y⟩ := rfl

/-- NE02 actually consumes the original tangent-first orientation of the
same quotient at the base of its section graph. -/
theorem actual_NE02_direction_sign_call
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (b : Module.Basis (Fin 2) ℝ V2)
    (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
    positiveQuotientFrame x d S.completion y.val
      (adaptedBasis x d n S hn D7 P y b
        (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y))) :=
  NE02.tangent_first_direction_sign x d n S hn D7 P
    (NE02.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) i y hy b hb

/-- NE02 evaluates the actual positive scaling of a section in that bundle. -/
def actual_NE02_pushOff_direction_call (s : NormalSection x d n S)
    (epsilon : ℝ) (he : 0 < epsilon)
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : OriginalSigma x d S.completion) :=
  NE02.positive_pushOff_direction x d n S hn D7 P
    (NE02.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) s epsilon he i y

/-- PH08 actually reads the delivered bundle's incoming and outgoing clock
transition laws at the same normal frames. -/
theorem actual_PH08_call
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (zi : physicalIncomingDisk) (zo : outgoingParameterOpen x d) (v : V2) :
    incomingPositiveFrameClock x d n S hn D7 P j zi
      (transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion zi) v) =
      transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion zi)
        (incomingPositiveFrameClock x d n S hn D7 P i zi v) ∧
    outgoingPositiveFrameClock x d n S hn D7 P j zo
      (transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion zo) v) =
      transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion zo)
        (outgoingPositiveFrameClock x d n S hn D7 P i zo v) := by
  let R := PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)
  exact ⟨(PH08.incoming_transition_clock_radius x d n S hn D7 P R i j zi v).1,
    (PH08.outgoing_transition_clock_radius x d n S hn D7 P R i j zo v).1⟩

/-- Concrete NE01 call at each original incoming base. -/
def actual_NE01_physical_incoming_call (z : physicalIncomingDisk) :=
  NE01.physicalIncomingCircles x d n S hn D7 P
    (NE01.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) z

/-- Concrete NE01 call at each original outgoing base and its original cap chart. -/
def actual_NE01_physical_outgoing_call (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) :=
  NE01.physicalOutgoingCircles x d n S hn D7 P
    (NE01.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) p z hz

/-- PH08 evaluates the original incoming readout on a supplied actual arrow. -/
def actual_PH08_incoming_arrow_call (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈
      P019MixedArrowClocks.incomingPhysicalImage x d n S) :=
  PH08.incomingArrowReadout x d n S hn D7 P
    (PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) a v hv hy

/-- PH08 evaluates the original outgoing readout on a supplied actual arrow. -/
def actual_PH08_outgoing_arrow_call (p : CapSurface x) (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈
      P019MixedArrowClocks.outgoingPhysicalImage x d n S p) :=
  PH08.outgoingArrowReadout x d n S hn D7 P
    (PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) p a v hv hy

/-- PH08 evaluates the retained ordinary inverse readout on a supplied arrow. -/
def actual_PH08_retained_arrow_call (C : AdaptedNormalChart S.completion)
    (a : D7.native.Arrow) (v : V4) (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈
      P019MixedArrowClocks.retainedPhysicalImage x d n S C) :=
  PH08.retainedArrowReadout x d n S hn D7 P
    (PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) C a v hv hy

/-- PH08 evaluates the native projection at the actual retained base in the
identical positive quotient frame. -/
def actual_PH08_retained_fixed_base_call
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
    (w : ℂ) (hw : w ∈ retainedNormalWindow x d n S p z) :=
  PH08.retainedFixedBaseClock x d n S hn D7 P
    (PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) i p z hz w hw

/-- PH08 evaluates the original retained clock on an actual physical circle. -/
def actual_PH08_retained_circle_call
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hw : r • (c : ℂ) ∈ retainedNormalWindow x d n S p z) :=
  PH08.retainedWholeCircle x d n S hn D7 P
    (PH08.receive x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5)) p z hz r hr c hw

#print axioms actual_NE01_physical_incoming_call
#print axioms actual_NE01_selected_incoming_call
#print axioms actual_NE01_selected_outgoing_call
#print axioms actual_PH08_selected_incoming_call
#print axioms actual_PH08_selected_outgoing_call
#print axioms actual_NE01_physical_outgoing_call
#print axioms actual_applications
#print axioms actual_NE01_call
#print axioms actual_NE02_call
#print axioms actual_NE02_direction_sign_call
#print axioms actual_NE02_pushOff_direction_call
#print axioms actual_PH08_call
#print axioms actual_PH08_incoming_arrow_call
#print axioms actual_PH08_outgoing_arrow_call
#print axioms actual_PH08_retained_arrow_call
#print axioms actual_PH08_retained_fixed_base_call
#print axioms actual_PH08_retained_circle_call
#print axioms NE01.quotient_exact_rank
#print axioms NE01.incoming_actual_degree
#print axioms NE01.outgoing_actual_degree
#print axioms NE02.tangent_first_direction_sign
#print axioms PH08.transition_smooth_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP04Receivers
