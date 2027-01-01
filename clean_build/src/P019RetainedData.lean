import P019RetainedFixedBase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedData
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


open P019RetainedClocks
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceNormalDeckAlgebra


open P019RetainedNative P019RetainedFixedBase

/-- Original retained normal coordinates and native projection, read in the
same positive quotient bundle. Chart changes retain their actual derivative
readback; no arbitrary chart change is asserted to preserve Euclidean radius. -/
structure RetainedClockData : Prop where
  retained_frame_quotient_square
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V4) :
      retainedFrameChange x d n S hn D7 P i C z hz
        (retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
          ((retainedOrdinaryTangent x d n S z).symm v)) =
      (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
        (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v)
  retained_actual_lift_in_positive_frame
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (w : ℂ) :
      (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
        (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z)
          (actualFullRetainedNormalLift x d n S C z w)) =
        retainedFrameChange x d n S hn D7 P i C z hz w
  retained_original_clock_readout
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V4) :
      retainedFrameReadout x d n S hn D7 P i C z hz
        ((positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
          (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v)) =
        retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
          ((retainedOrdinaryTangent x d n S z).symm v)
  retained_original_radius_readout
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V4) :
      retainedFrameRadius x d n S hn D7 P i C z hz
        ((positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
          (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z) v)) =
        ‖retainedChartNormalDerivative x d S.completion C (Completion.surfaceMap d.disk z.val)
          ((retainedOrdinaryTangent x d n S z).symm v)‖
  retained_positive_circle_radius
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target)
      (r : ℝ) (hr : 0 < r) (c : Circle) :
      retainedFrameRadius x d n S hn D7 P i C z hz
        (retainedFrameChange x d n S hn D7 P i C z hz (r • (c : ℂ))) = r
  retained_frame_transition_readout
      (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V2) :
      retainedFrameReadout x d n S hn D7 P j C z hz
        (transition x d n S hn D7 P i j (retainedInDivisor x d S.completion z) v) =
      retainedFrameReadout x d n S hn D7 P i C z hz v
  retained_frame_transition_radius
      (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (C : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target) (v : V2) :
      retainedFrameRadius x d n S hn D7 P j C z hz
        (transition x d n S hn D7 P i j (retainedInDivisor x d S.completion z) v) =
      retainedFrameRadius x d n S hn D7 P i C z hz v
  retained_actual_chart_transition
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (C C' : AdaptedNormalChart S.completion) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ C.chart.target)
      (hz' : Completion.surfaceMap d.disk z.val ∈ C'.chart.target) (w : ℂ) :
      retainedFrameReadout x d n S hn D7 P i C' z hz'
        (retainedFrameChange x d n S hn D7 P i C z hz w) =
      retainedChartNormalDerivative x d S.completion C' (Completion.surfaceMap d.disk z.val)
        (actualRetainedNormalLift x d S.completion C (Completion.surfaceMap d.disk z.val) w)
  retained_standard_physical_coordinate (v : V4) :
      incomingNormalCoordinate v = retainedUnknotComparison (retainedStandardComplex v)
  retained_standard_native_coordinate (v : V4) :
      retainedStandardComplex (normalUniformizingCoordinates n v) =
        nativeComplexCover n (retainedStandardComplex v)
  actual_retained_projection_clock (p : Completion.Surface d.disk) (v : V4)
      (hv : v ∈ retained949Domain x d n S p) :
      actualRetainedProjectionClock x d n S p v = nativeComplexCover n (retainedStandardComplex v)
  same_D7_retained_projection (i : Fin D7.charts.finite.size)
      (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
      (hi : D7.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
      (v : V4) (hv : v ∈ retained949Domain x d n S p) :
      D7.native.projection i (retainedD7Source x d n S p bp v) =
        rightInclusion (actualTwoCapOverlap x d S.completion)
          ⟨uniformizingMap S.completion n (S.atlas.charts p).chart v,hv.2⟩
  same_D7_retained_domain (i : Fin D7.charts.finite.size)
      (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
      (hi : D7.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
      (v : V4) (hv : retainedD7Source x d n S p bp v ∈ D7.native.domain i) :
      v ∈ retained949Domain x d n S p
  same_D7_retained_arrow_clock (i j : Fin D7.charts.finite.size)
      (p p' : Completion.Surface d.disk)
      (bp : retained949Domain x d n S p) (bp' : retained949Domain x d n S p')
      (hi : D7.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
      (hj : D7.charts.finite.index j = Sum.inr (Sum.inr (Sum.inl ⟨p',bp'⟩)))
      (v v' : V4)
      (hv : retainedD7Source x d n S p bp v ∈ D7.native.domain i)
      (hv' : retainedD7Source x d n S p' bp' v' ∈ D7.native.domain j)
      (same : D7.native.projection i (retainedD7Source x d n S p bp v) =
        D7.native.projection j (retainedD7Source x d n S p' bp' v')) :
      retainedStandardComplex ((S.atlas.charts p').chart.chart.symm
        ((S.atlas.charts p).chart.chart (normalUniformizingCoordinates n v))) =
        nativeComplexCover n (retainedStandardComplex v') ∧
      ∃ a : D7.native.Arrow,
        D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
        retainedD7Source x d n S p bp v ∈ D7.native.arrowDomain a ∧
        D7.native.arrow a (retainedD7Source x d n S p bp v) = retainedD7Source x d n S p' bp' v' ∧
        0 < LinearMap.det (D7.native.derivative a
          (retainedD7Source x d n S p bp v)).toLinearEquiv.toLinearMap
  actual_retained_projection_positive_frame
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
      (v : V4) (hv : v ∈ retained949Domain x d n S p) :
      retainedFrameChange x d n S hn D7 P i (S.atlas.charts p).chart z hz
        (incomingNormalCoordinate ((S.atlas.charts p).chart.chart.symm
          (uniformizingMap S.completion n (S.atlas.charts p).chart v))) =
      retainedNativeFrameChange x d n S hn D7 P i p z hz
        (nativeComplexCover n (retainedStandardComplex v))
  actual_retained_projection_radius
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
      (v : V4) (hv : v ∈ retained949Domain x d n S p) :
      retainedNativeFrameRadius x d n S hn D7 P i p z hz
        (retainedNativeFrameChange x d n S hn D7 P i p z hz
          (actualRetainedProjectionClock x d n S p v)) = ‖normalProjection v‖

  given_D7_retained_arrow_clock (a : D7.native.Arrow)
      (p p' : Completion.Surface d.disk)
      (bp : retained949Domain x d n S p) (bp' : retained949Domain x d n S p')
      (hi : D7.charts.finite.index (D7.native.sourceChart a) = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
      (hj : D7.charts.finite.index (D7.native.targetChart a) = Sum.inr (Sum.inr (Sum.inl ⟨p',bp'⟩)))
      (v : V4) (hv : retainedD7Source x d n S p bp v ∈ D7.native.arrowDomain a) :
      let v' := (Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p' bp'.val)).symm
        (D7.native.arrow a (retainedD7Source x d n S p bp v))
      retainedStandardComplex ((S.atlas.charts p').chart.chart.symm
        ((S.atlas.charts p).chart.chart (normalUniformizingCoordinates n v))) =
        nativeComplexCover n (retainedStandardComplex v') ∧
      0 < LinearMap.det (D7.native.derivative a
        (retainedD7Source x d n S p bp v)).toLinearEquiv.toLinearMap

  retained_base_normal_zero (p : Completion.Surface d.disk)
      (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) :
      normalProjection (retainedBaseCoordinates x d n S p z) = 0

  retained_fixed_base_coordinate (p : Completion.Surface d.disk)
      (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
      retainedStandardComplex (retainedFixedBaseParameter x d n S p z w) = w

  retained_fixed_base_native (p : Completion.Surface d.disk)
      (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
      normalUniformizingCoordinates n (retainedFixedBaseParameter x d n S p z w) =
        retainedFixedBaseParameter x d n S p z (nativeComplexCover n w)

  retained_fixed_base_projection (p : Completion.Surface d.disk)
      (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
      uniformizingMap S.completion n (S.atlas.charts p).chart
        (retainedFixedBaseParameter x d n S p z w) =
        (S.atlas.charts p).chart.chart
          (retainedFixedBaseParameter x d n S p z (nativeComplexCover n w))

  retained_circle_radius_exists (p : Completion.Surface d.disk)
      (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) :
      ∃ r : ℝ, 0 < r ∧ ∀ c : Circle, r • (c : ℂ) ∈ retainedNormalWindow x d n S p z

  retained_fixed_base_positive_frame
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
      (w : ℂ) (hw : w ∈ retainedNormalWindow x d n S p z) :
      retainedFrameChange x d n S hn D7 P i (S.atlas.charts p).chart z hz
        (incomingNormalCoordinate ((S.atlas.charts p).chart.chart.symm
          (uniformizingMap S.completion n (S.atlas.charts p).chart
            (retainedFixedBaseParameter x d n S p z w)))) =
        retainedNativeFrameChange x d n S hn D7 P i p z hz (nativeComplexCover n w)

  retained_standard_lift_positive_frame
      (i : (positiveFrameCover x d n S hn D7 P).Index)
      (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
      (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
        (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z)
          (retainedStandardNormalLift x d n S p z w)) =
        retainedNativeFrameChange x d n S hn D7 P i p z hz w

  retained_actual_circle_clock (p : Completion.Surface d.disk)
      (z : originalSurfacePortion x d S.completion)
      (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
      (r : ℝ) (hr : 0 < r) (c : Circle)
      (hw : r • (c : ℂ) ∈ retainedNormalWindow x d n S p z) :
      actualRetainedProjectionClock x d n S p (retainedFixedBaseParameter x d n S p z (r • (c : ℂ))) =
        r • (nativeCircleMap n c : ℂ)

/-- All retained fields are derived from the unchanged original input. -/
theorem actualRetainedClockData : RetainedClockData x d n S hn D7 P where
  retained_frame_quotient_square := P019RetainedClocks.retained_frame_quotient_square x d n S hn D7 P
  retained_actual_lift_in_positive_frame := P019RetainedClocks.retained_actual_lift_in_positive_frame x d n S hn D7 P
  retained_original_clock_readout := P019RetainedClocks.retained_original_clock_readout x d n S hn D7 P
  retained_original_radius_readout := P019RetainedClocks.retained_original_radius_readout x d n S hn D7 P
  retained_positive_circle_radius := P019RetainedClocks.retained_positive_circle_radius x d n S hn D7 P
  retained_frame_transition_readout := P019RetainedClocks.retained_frame_transition_readout x d n S hn D7 P
  retained_frame_transition_radius := P019RetainedClocks.retained_frame_transition_radius x d n S hn D7 P
  retained_actual_chart_transition := P019RetainedClocks.retained_actual_chart_transition x d n S hn D7 P
  retained_standard_physical_coordinate := P019RetainedNative.retained_standard_physical_coordinate 
  retained_standard_native_coordinate := P019RetainedNative.retained_standard_native_coordinate n
  actual_retained_projection_clock := P019RetainedNative.actual_retained_projection_clock x d n S
  same_D7_retained_projection := P019RetainedNative.same_D7_retained_projection x d n S hn D7
  same_D7_retained_domain := P019RetainedNative.same_D7_retained_domain x d n S hn D7
  same_D7_retained_arrow_clock := P019RetainedNative.same_D7_retained_arrow_clock x d n S hn D7
  actual_retained_projection_positive_frame := P019RetainedNative.actual_retained_projection_positive_frame x d n S hn D7 P
  actual_retained_projection_radius := P019RetainedNative.actual_retained_projection_radius x d n S hn D7 P

  given_D7_retained_arrow_clock := P019RetainedNative.given_D7_retained_arrow_clock x d n S hn D7

  retained_base_normal_zero := P019RetainedFixedBase.retained_base_normal_zero x d n S
  retained_fixed_base_coordinate := P019RetainedFixedBase.retained_fixed_base_coordinate x d n S
  retained_fixed_base_native := P019RetainedFixedBase.retained_fixed_base_native x d n S
  retained_fixed_base_projection := P019RetainedFixedBase.retained_fixed_base_projection x d n S
  retained_circle_radius_exists := P019RetainedFixedBase.retained_circle_radius_exists x d n S
  retained_fixed_base_positive_frame := P019RetainedFixedBase.retained_fixed_base_positive_frame x d n S hn D7 P
  retained_standard_lift_positive_frame := P019RetainedFixedBase.retained_standard_lift_positive_frame x d n S hn D7 P
  retained_actual_circle_clock := P019RetainedFixedBase.retained_actual_circle_clock x d n S

#print axioms actualRetainedClockData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedData
