import P015SameIncomingCollarMeasure
import P015SameOutgoingCollarMeasure
import P015OutgoingFullOrientation
import P015IncomingOrientationSmooth
import P015ActualCylinders
import P015IncomingNativeJets
import P015IncomingSelectedDeck

/-!
Original C0306-040 / GG41.  The two carriers are the literal full outgoing
GG25 boundary and the original incoming native UnitS3 upstairs.  Their clocks
are independent copies of the full real line.  All outgoing geometry is built
from one original C0 metric/measure/GG07/GG08 choice; the incoming geometry is
the original native cap metric from the same S.  The late reduction input is
not an early hypothesis of this construction.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.defProp false
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG02 Geometry.GG01 Geometry.GG25Canonical
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open Geometry.GG41IncomingMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
local instance gg41NativeSlot1 : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance gg41NativeSlot2 : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance gg41NativeSlot3 : MeasurableSpace IncomingBoundary := borel _
local instance gg41NativeSlot4 : BorelSpace IncomingBoundary := ⟨rfl⟩
local instance gg41NativeSlot5 (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

/-- The original GG25 output with exactly the original positive degree. -/
def GG41OriginalFilledFrame :=
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  GG25Data x d S hS hAb anchor

/-- The two constructed full cylinders and their literal original input
witnesses.  The equalities make the actual chart/clock/metric/volume choices
part of the data, so the receiver cannot silently select another cylinder. -/
def GG41Data :=
  Σ' B : GG41OriginalSelection x d n S hn anchor,
  Σ' _reference : GG13Data S hS,
  Σ' _filledFrame : GG41OriginalFilledFrame x d n S hS hn hAb anchor,
  {C : FullCylinderGeometry (OutgoingBoundary x d n) (OutgoingChartIndex x d n hn) ×
       FullCylinderGeometry IncomingBoundary IncomingChartIndex //
    C.1 = B.outgoing ∧ C.2 = incomingFullCylinder x d S hS hn}

namespace GG41Data
variable {x d n S hS hn hAb anchor}
  (G : GG41Data x d n S hS hn hAb anchor)

def original : GG41OriginalSelection x d n S hn anchor := G.1

def reference : GG13Data S hS := G.2.1

def filledFrame : GG41OriginalFilledFrame x d n S hS hn hAb anchor := G.2.2.1

def outgoing : FullCylinderGeometry (OutgoingBoundary x d n) (OutgoingChartIndex x d n hn) :=
  G.2.2.2.val.1

def incoming : FullCylinderGeometry IncomingBoundary IncomingChartIndex := G.2.2.2.val.2

theorem outgoing_same : G.outgoing = G.original.outgoing := G.2.2.2.property.1

theorem incoming_same : G.incoming = incomingFullCylinder x d S hS hn := G.2.2.2.property.2

def nativeMetric : GG08Data x d n S hn G.original.g G.original.D := G.original.metric

def outgoingBoundaryTensor := outgoingBoundaryMetric x d n hn G.original.g

def incomingBoundaryTensor (_G : GG41Data x d n S hS hn hAb anchor) := Geometry.GG41.incomingNativeBoundaryTensor x d S hn

def outgoingCollar (_G : GG41Data x d n S hS hn hAb anchor) := outgoingCollarRawCylinder x d n hn

def incomingCollar (_G : GG41Data x d n S hS hn hAb anchor) := incomingCollarRawCylinder x d n

/-- The actual filled GG25 frame is read on the same full original product graph. -/
def outgoingCollarFrame (p : OutgoingBoundary x d n × capAttachmentTimeOpen x d) :=
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  G.filledFrame.frame (outgoingFullProductHomeomorph x d n hn p)

theorem outgoing_exact_chart (i : OutgoingChartIndex x d n hn) (a : ℝ) :
    G.outgoing.translatedChart i a = outgoingCylinderChart x d n hn i a := by
  rw [G.outgoing_same]
  rfl

theorem incoming_exact_chart (i : IncomingChartIndex) (a : ℝ) :
    G.incoming.translatedChart i a = incomingCylinderChart i a := by
  rw [G.incoming_same]
  rfl

theorem outgoing_exact_metric (i : OutgoingChartIndex x d n hn) (p u v : Model) :
    G.outgoing.metric i p u v =
      G.original.g (outgoingBoundaryParameter x d n hn i p.1)
        (outgoingBoundaryParameterTangent x d n hn i p.1 u.1)
        (outgoingBoundaryParameterTangent x d n hn i p.1 v.1) + u.2*v.2 := by
  rw [G.outgoing_same]
  rfl

theorem incoming_exact_metric (i : IncomingChartIndex) (p u v : Model) :
    G.incoming.metric i p u v =
      Geometry.GG41.incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm p.1)
        (incomingFixedBoundaryTangent i p.1 u.1)
        (incomingFixedBoundaryTangent i p.1 v.1) + u.2*v.2 := by
  rw [G.incoming_same]
  rfl

theorem outgoing_exact_volume : G.outgoing.measure = G.original.outgoingProductVolume := by
  rw [G.outgoing_same]
  rfl

theorem incoming_exact_volume : G.incoming.measure = incomingCylinderMeasure x d S hS hn := by
  rw [G.incoming_same]
  rfl

theorem same_accepted_clock : G.original.D.charts.beta = G.original.gamma := G.original.same_beta

theorem same_accepted_D5 : GG05Data x d n S hn G.original.g G.original.D.charts.beta :=
  G.original.sameD5

/-- The original physical finite measure stays the same; no whole infinite
cylinder measure is identified with this finite attached measure. -/
theorem original_physical_finite : IsFiniteMeasure G.original.mu := G.original.finite

/-- Original outgoing normal-first boundary orientation and positive raw dt. -/
def outgoingOrientation (_G : GG41Data x d n S hS hn hAb anchor) :=
  outgoingCylinderOrientation x d n hn

def incomingOrientation (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingBoundaryOrientation

def incomingOrientationCalibration (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingFixedOrientationSign

def incoming_orientation_nonzero (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingBoundaryOrientation_ne_zero

def incoming_orientation_transition (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingFixedTransition_calibrated_det_positive

def incoming_orientation_timeLast (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingFixed_cap_timeLast_positive x d

def incoming_orientation_smooth (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingFixedOrientationSign_locally_constant

/-- The literal full accepted outgoing graph, including every sheet and axis,
is a native diffeomorphism at the unchanged original accepted width. -/
def outgoingAcceptedNativeDiffeomorph :=
  sameOutgoingAcceptedDiffeomorph x d n S hn anchor G.original hS

def outgoingAccepted_forward_smooth :=
  sameOutgoingAcceptedProductCap_smooth x d n S hn anchor G.original hS

def outgoingAccepted_inverse_smooth :=
  sameOutgoingAcceptedProductInverse_smooth x d n S hn anchor G.original hS

/-- Same physical outgoing cap tensor equals the actual boundary tensor plus
the raw-time unit metric on the complete accepted collar. -/
def outgoing_actual_product_metric :=
  sameOutgoingAccepted_product_metric x d n S hn anchor G.original hS

def outgoing_actual_metric_bothSlots :=
  sameOutgoingAccepted_metric_both_slots x d n S hn anchor G.original hS

def outgoing_actual_raw_time_unit_mixed :=
  sameOutgoingAccepted_raw_time_unit_mixed x d n S hn anchor G.original hS

/-- The finite translated charts are actual native partial diffeomorphisms. -/
def outgoing_native_chart (_G : GG41Data x d n S hS hn hAb anchor) :=
  outgoingCylinderChartNativeDiffeomorph x d n hn

def incoming_native_chart (_G : GG41Data x d n S hS hn hAb anchor) :=
  incomingCylinderChartNativeDiffeomorph

def outgoing_native_chart_smooth (_G : GG41Data x d n S hS hn hAb anchor) :=
  outgoingCylinderChart_native_smooth x d n hn

def incoming_native_chart_smooth (_G : GG41Data x d n S hS hn hAb anchor) :=
  incomingCylinderChart_native_smooth

/-- The actual full outgoing product map has the original normal-first
boundary orientation with raw time last, hence negative sign against +cap. -/
def outgoing_actual_orientation_signed :=
  outgoingFixedSignedJacobian_negative x d n S hn anchor G.original hS

def outgoing_actual_orientation_continuous :=
  outgoingFixedSignedJacobian_continuousAt x d n S hn anchor G.original hS

/-- Its sign is positive against the original outgoing negative cap convention. -/
def outgoing_actual_orientation_negativeCap :=
  outgoingFixedCapParameter_negativeCap_orientation x d n S hn anchor G.original hS

/-- Literal original D5 SC02 calibration at the same actual native chart point. -/
def outgoing_actual_orientation_originalSC02 :=
  outgoingFixedCapParameter_originalSC02_orientation x d n S hn anchor G.original hS

def outgoing_orientation_transition (_G : GG41Data x d n S hS hn hAb anchor) :=
  outgoingCylinderOrientation_transition x d n hn

/-- Original incoming full native annular maps, with their actual inverses. -/
def incomingOriginalCollar_forward_smooth (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingOriginalCollar_forward_smooth x d

def incomingOriginalCollar_inverse_smooth (_G : GG41Data x d n S hS hn hAb anchor) :=
  Geometry.GG41.incomingOriginalCollar_inverse_smooth x d

/-- Both actual cap slots split at every point of the SAME accepted D5 collar. -/
theorem incoming_actual_product_metric (p : Geometry.GG41.IncomingNativeProduct x d)
    (hp : p.2.val < G.original.D.charts.beta)
    (v w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    Geometry.GG41.incomingNativeProductTensor x d S hn p v w =
      G.incomingBoundaryTensor p.1 v.1 w.1 + v.2*w.2 := by
  have hb : G.original.D.charts.beta = G.original.gamma := G.same_accepted_clock
  have hsmall : p.2.val < SourceActualIncomingMetricWindows001.incomingMetricUniformWidth x d := by
    rw [hb] at hp
    exact lt_of_lt_of_le hp G.original.gamma_le_incoming
  exact Geometry.GG41.incomingNativeProductTensor_product x d S hS hn p hsmall v w

/-- The actual fixed cap parameter uses the same original inverse boundary
chart derivative in BOTH slots and the unchanged unit raw-time direction. -/
def outgoing_actual_fixed_parameter_metric :=
  Geometry.GG41OutgoingPhysicalMeasure.outgoingFixedCapParameterTensor_product
    x d n S hn anchor G.original hS

def outgoing_actual_fixed_parameter_density :=
  Geometry.GG41OutgoingPhysicalMeasure.outgoingFixedCapParameter_density
    x d n S hn anchor G.original hS

/-- Exact full native outgoing cap volume; every native sheet and axis is
included before the original physical normalization. -/
def outgoing_actual_native_measure :=
  Geometry.GG41OutgoingPhysicalMeasure.sameOutgoingMetricVolume_product_pushforward
    x d n S hn anchor G.original hS

def outgoing_actual_projected_measure :=
  Geometry.GG41OutgoingPhysicalMeasure.sameOutgoingPhysicalMeasure_product_pushforward
    x d n S hn anchor G.original hS

/-- The SAME GG07/GG08 physical mu on the whole literal accepted D5 collar. -/
def outgoing_actual_physical_measure :=
  Geometry.GG41OutgoingPhysicalMeasure.sameOutgoingFullMu_product_fullD5Collar
    x d n S hn anchor G.original hS

/-- The native original collar product is literally the restriction of THIS
full outgoing cylinder measure in the retained raw band (2,2+gamma). -/
theorem outgoing_actual_clock_measure :
    Measure.map (fun p : OutgoingBoundary x d n × outgoingSmallTime G.original.gamma =>
      (p.1,2+p.2.val))
      (G.outgoing.boundaryMeasure.prod
        (Geometry.GG41OutgoingPhysicalMeasure.outgoingAcceptedRawTimeMeasure G.original.gamma)) =
    G.outgoing.measure.restrict (univ ×ˢ Ioo 2 (2+G.original.gamma)) := by
  rw [G.outgoing_same]
  exact Geometry.GG41OriginalClockMeasure.sameOutgoingBoundaryProduct_originalClock_restriction
    x d n S hn anchor G.original

theorem incoming_actual_clock_measure :
    Measure.map (fun p : IncomingBoundary × capAttachmentTimeOpen x d => (p.1,2+p.2.val))
      (G.incoming.boundaryMeasure.prod
        (Geometry.GG41IncomingCollarGlobal.incomingRawTimeMeasure x d G.original.gamma)) =
    G.incoming.measure.restrict (univ ×ˢ Ioo 2 (2+G.original.gamma)) := by
  rw [G.incoming_same]
  exact Geometry.GG41OriginalClockMeasure.sameIncomingBoundaryProduct_originalClock_restriction
    x d n S hn anchor G.original hS

def outgoing_actual_physical_clock_measure :=
  Geometry.GG41OriginalClockMeasure.sameOutgoingPhysicalBoundaryProduct_originalClock_restriction
    x d n S hn anchor G.original

def incoming_actual_physical_clock_measure :=
  Geometry.GG41OriginalClockMeasure.sameIncomingPhysicalBoundaryProduct_originalClock_restriction
    x d n S hn anchor G.original hS

/-- Exact original physical measure, with one original degree normalization. -/
def incoming_actual_physical_measure :=
  Geometry.GG41SameIncomingMeasure.sameIncomingPhysicalMeasure_fullD5Collar
    x d S hS hn anchor G.original

/-- The full original signed D5 selector at the literal same GG07 beta. -/
def incomingSelected :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  Window812.P012IncomingSelection.ofD5 x d S hn G.original.g G.original.D.charts.beta
    G.same_accepted_D5

def incomingSelected_sameClock :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  Window812.P012IncomingSelection.ofD5_clockBound x d S hn G.original.g G.original.D.charts.beta
    G.same_accepted_D5

/-- Each selected source has the genuine original native product homeomorphism. -/
def incomingSelected_nativeProduct :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.incomingSelected p a ha b hb below
    Geometry.GG41.incomingD5ProductHomeomorph N

def incomingSelected_tangent_bothSlots :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.incomingSelected p a ha b hb below
    Geometry.GG41.incomingD5Product_tangent_bothSlots N

def incomingSelected_allFiniteJets :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.incomingSelected p a ha b hb below
    Geometry.GG41.incomingD5ProductCapReadout_allJets N

def incomingSelected_allFiniteJetsWithin :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.incomingSelected p a ha b hb below
    Geometry.GG41.incomingD5ProductCapReadout_allJetsWithin N

def incomingSelected_inverseJets :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.incomingSelected p a ha b hb below
    Geometry.GG41.incomingD5InverseRoundTrip_allJets N

def incomingSelected_forwardJets :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.incomingSelected p a ha b hb below
    Geometry.GG41.incomingD5ForwardRoundTrip_allJets N

/-- The outgoing native window is selected from the very same accepted D5,
with its original source point, physical base and literal beta inequality. -/
def outgoingSelected :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    Classical.choice (P012Original.originalOutgoingWindow_ofActualD5 x d n S hn
      G.original.g G.original.D.charts.beta G.same_accepted_D5 p a ha b hb below)

def outgoingSelected_nativeProduct :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5ProductHomeomorph N

def outgoingSelected_sameClock :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5ProductForward_sameClock N

/-- Every point of the actual selected product window, including its axis,
lies strictly below the original accepted beta. -/
def outgoingSelected_belowBeta :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5ProductForward_below_beta N

def outgoingSelected_target_belowBeta :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5ProductOpen_below_beta N

def outgoingSelected_tangent_leftSlot :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5CapReadout_tangent_leftInv N

def outgoingSelected_tangent_rightSlot :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5CapReadout_tangent_rightInv N

def outgoingSelected_allFiniteJets :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5NativeCoordinateReadout_allJets N

def outgoingSelected_allFiniteJetsWithin :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5NativeCoordinateReadout_allJetsWithin N

def outgoingSelected_coordinateJets :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5ProductCoordinateMap_allJets N

def outgoingSelected_inverseJets :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5InverseRoundTrip_allJets N

def outgoingSelected_forwardJets :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5ForwardRoundTrip_allJets N

def outgoingSelected_orientation :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5Product_signed_jacobian_positive N

def outgoingSelected_deck :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5Product_cap_deck N

def outgoingSelected_deck_sameClock :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below =>
    let N := G.outgoingSelected p a ha b hb below
    outgoingD5Product_deck_sameClock N

/-- The selected same-D5 map has a genuine native product inverse, with the
actual same-witness full-collar smoothness discharged internally. -/
def outgoingSelected_nativeDiffeomorph :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below q₀ =>
    let N := G.outgoingSelected p a ha b hb below
    sameOutgoingD5ProductDiffeomorph x d n S hn anchor G.original hS N q₀

def outgoingSelected_native_tangent_bothSlots :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun p a ha b hb below q₀ =>
    let N := G.outgoingSelected p a ha b hb below
    sameOutgoingD5Product_tangent_inverse x d n S hn anchor G.original hS N q₀

/-- Direct original inputs, with the chosen C0 tuple supplied exactly once. -/
def ofSameWitness (B : GG41OriginalSelection x d n S hn anchor)
    (D13 : GG13Data S hS) (D25 : GG41OriginalFilledFrame x d n S hS hn hAb anchor) :
    GG41Data x d n S hS hn hAb anchor :=
  ⟨B,D13,D25,⟨(B.outgoing,incomingFullCylinder x d S hS hn),rfl,rfl⟩⟩

/-- The original constructor retains hS/hAb before any later reduction input. -/
def ofOriginal (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
    (hInput : SourceEndpointContracts.Task0306.Input)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
    (D25 : letI : NeZero n := ⟨Nat.ne_of_gt hn⟩; GG25Data x d S hS hAb anchor) :
    GG41Data x d n S hS hn hAb anchor :=
  ofSameWitness (GG41OriginalSelection.ofOriginal x d n S hn anchor hS hInput hAb pos)
    (GG13Data.ofActual S hS hAb) D25

#print axioms ofOriginal
#print axioms outgoing_exact_metric
#print axioms incoming_exact_metric
#print axioms outgoing_actual_physical_measure
#print axioms outgoing_actual_orientation_originalSC02
#print axioms outgoing_actual_clock_measure
#print axioms incoming_actual_clock_measure
end GG41Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
