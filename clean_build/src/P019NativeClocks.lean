import P019ClockFixedBase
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

open KnotHolonomy.Topology.CircleFundamentalGroup

/-- The original physical positive-radius circle expressed in the produced
positive normal frame; no replacement radius is introduced. -/
def incomingPositiveCircleParameter
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk)
    (r : ℝ) (c : Circle) : V2 :=
  incomingFrameChange x d n S hn D7 P i z (r • (c : ℂ))

theorem incoming_positive_circle_radius
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle) :
    incomingPositiveFrameRadius x d n S hn D7 P i z
      (incomingPositiveCircleParameter x d n S hn D7 P i z r c) = r := by
  unfold incomingPositiveFrameRadius incomingPositiveCircleParameter
  rw [LinearEquiv.symm_apply_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, Circle.norm_coe, mul_one]

/-- On the same positive frame circle, the actual clock is exactly its native
circle projection, with the original radius. -/
theorem incoming_positive_circle_projection
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle) :
    incomingPositiveFrameClock x d n S hn D7 P i z
      (incomingPositiveCircleParameter x d n S hn D7 P i z r c) =
      incomingPositiveCircleParameter x d n S hn D7 P i z r (nativeCircleMap n c) := by
  unfold incomingPositiveFrameClock incomingPositiveCircleParameter
  rw [LinearEquiv.symm_apply_apply, native_positive_radius_circle n r hr c]

/-- Literal actual cap projection agrees with the same positive-frame circle map. -/
theorem incoming_actual_positive_circle_projection
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hw : r • (c : ℂ) ∈ incomingNormalWindow z) :
    incomingFrameChange x d n S hn D7 P i z
      (incomingNormalCoordinate
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw)).val) =
      incomingPositiveCircleParameter x d n S hn D7 P i z r (nativeCircleMap n c) := by
  rw [incoming_actual_circle_clock n z r hr c hw]
  rfl

/-- The complete incoming normal-circle result is produced at every original
physical base point.  Positivity, radius, and degree use the same quotient. -/
theorem incoming_same_positive_frame_degree (z : physicalIncomingDisk) :
    0 < actualNormalForm x d n S hn D7 P
      (incomingDiskInDivisor x d S.completion z) (incomingClockQuotientBasis x d n S z) ∧
    ∃ (r : ℝ) (hr : 0 < r)
      (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z),
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq (actualIncomingCircleMap n z r hr hwin)
          (actualIncomingCircleMap_one n z r hr hwin) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) ∧
      ∀ i : (positiveFrameCover x d n S hn D7 P).Index,
        incomingDiskInDivisor x d S.completion z ∈
          (positiveFrameCover x d n S hn D7 P).source i →
        0 < (incomingClockQuotientBasis x d n S z).det
          (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i
            (incomingDiskInDivisor x d S.completion z))) ∧
        ∀ c : Circle,
          incomingFrameChange x d n S hn D7 P i z
            (incomingNormalCoordinate
              (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c))).val) =
            incomingPositiveCircleParameter x d n S hn D7 P i z r (nativeCircleMap n c) ∧
          incomingPositiveFrameRadius x d n S hn D7 P i z
            (incomingPositiveCircleParameter x d n S hn D7 P i z r c) = r := by
  refine ⟨incoming_native_basis_positive x d n S hn D7 P z, ?_⟩
  obtain ⟨r, hr, hwin⟩ := incoming_circle_radius_exists z
  refine ⟨r, hr, hwin, actual_incoming_circle_degree n z r hr hwin, ?_⟩
  intro i hi
  refine ⟨incoming_to_bundle_basis_det_positive x d n S hn D7 P i z hi, ?_⟩
  intro c
  exact ⟨incoming_actual_positive_circle_projection x d n S hn D7 P i z r hr c (hwin c),
    incoming_positive_circle_radius x d n S hn D7 P i z r hr c⟩

theorem nativeCircleMap_exp (theta : ℝ) :
    nativeCircleMap n (Circle.exp theta) = Circle.exp ((n : ℝ) * theta) := by
  rw [nativeCircleMap_eq_original_power, Circle.exp_natCast_mul]
  rfl

/-- Exact angle correspondence and positive original arrow for any two selected
incoming D7 slots over the same actual projection point. -/
theorem same_D7_incoming_angle_arrow
    (i j : Fin D7.charts.finite.size) (center center' : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center))
    (hj : D7.charts.finite.index j = Sum.inr (Sum.inl center'))
    (z z' : physicalIncomingDisk) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (theta theta' : ℝ)
    (hw : r • (Circle.exp theta : ℂ) ∈ incomingNormalWindow z)
    (hw' : r' • (Circle.exp theta' : ℂ) ∈ incomingNormalWindow z')
    (same : D7.native.projection i (incomingNormalPoint z (r • (Circle.exp theta : ℂ)) hw).val =
      D7.native.projection j (incomingNormalPoint z' (r' • (Circle.exp theta' : ℂ)) hw').val) :
    r = r' ∧ Circle.exp ((n : ℝ) * theta) = Circle.exp ((n : ℝ) * theta') ∧
    ∃ a : D7.native.Arrow,
      D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
      (incomingNormalPoint z (r • (Circle.exp theta : ℂ)) hw).val ∈ D7.native.arrowDomain a ∧
      D7.native.arrow a (incomingNormalPoint z (r • (Circle.exp theta : ℂ)) hw).val =
        (incomingNormalPoint z' (r' • (Circle.exp theta' : ℂ)) hw').val ∧
      0 < LinearMap.det (D7.native.derivative a
        (incomingNormalPoint z (r • (Circle.exp theta : ℂ)) hw).val).toLinearEquiv.toLinearMap := by
  simpa only [nativeCircleMap_exp] using
    same_D7_incoming_arrow_clock x d n S hn D7 i j center center' hi hj
      z z' r r' hr hr' (Circle.exp theta) (Circle.exp theta') hw hw' same

/-- Incoming GP04 output on the original physical quotient, positive frame,
actual native cap projection and unchanged D7. All fields are conclusions. -/
structure IncomingClockData : Prop where
  quotient_square : ∀ (i : (positiveFrameCover x d n S hn D7 P).Index)
      (z : physicalIncomingDisk) (v : V4),
    incomingFrameChange x d n S hn D7 P i z
      (incomingNormalQuotientEquiv x d n S z
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z) v)) =
      (positiveFrameCover x d n S hn D7 P).frame i
        (incomingDiskInDivisor x d S.completion z)
        (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z) v)
  native_positive : ∀ z : physicalIncomingDisk,
    0 < actualNormalForm x d n S hn D7 P
      (incomingDiskInDivisor x d S.completion z) (incomingClockQuotientBasis x d n S z)
  positive_change : ∀ (i : (positiveFrameCover x d n S hn D7 P).Index)
      (z : physicalIncomingDisk),
    incomingDiskInDivisor x d S.completion z ∈ (positiveFrameCover x d n S hn D7 P).source i →
    0 < (incomingClockQuotientBasis x d n S z).det
      (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i
        (incomingDiskInDivisor x d S.completion z)))
  fixed_base : ∀ (z : physicalIncomingDisk) (w : ℂ) (hw : w ∈ incomingNormalWindow z),
    incomingNativeBallMap n (incomingNormalPoint z w hw) =
      incomingNormalPoint z (nativeComplexCover n w) (incoming_normal_window_native n z w hw)
  radius_exists : ∀ z : physicalIncomingDisk,
    ∃ r : ℝ, 0 < r ∧ ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z
  actual_circle : ∀ (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r) (c : Circle)
      (hw : r • (c : ℂ) ∈ incomingNormalWindow z),
    incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw)).val =
      r • (nativeCircleMap n c : ℂ)
  actual_radius : ∀ (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r) (c : Circle)
      (hw : r • (c : ℂ) ∈ incomingNormalWindow z),
    ‖incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw)).val‖ = r
  degree : ∀ (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
      (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z),
    circlePi1EquivInt
      (FundamentalGroup.mapOfEq (actualIncomingCircleMap n z r hr hwin)
        (actualIncomingCircleMap_one n z r hr hwin) positiveClass) =
      Multiplicative.ofAdd (n : ℤ)
  same_positive_circle : ∀ (i : (positiveFrameCover x d n S hn D7 P).Index)
      (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r) (c : Circle)
      (hw : r • (c : ℂ) ∈ incomingNormalWindow z),
    incomingFrameChange x d n S hn D7 P i z
      (incomingNormalCoordinate
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw)).val) =
      incomingPositiveCircleParameter x d n S hn D7 P i z r (nativeCircleMap n c)
  same_positive_radius : ∀ (i : (positiveFrameCover x d n S hn D7 P).Index)
      (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r) (c : Circle),
    incomingPositiveFrameRadius x d n S hn D7 P i z
      (incomingPositiveCircleParameter x d n S hn D7 P i z r c) = r
  frame_clock : ∀ (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (z : physicalIncomingDisk) (v : V2),
    incomingPositiveFrameClock x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion z) v) =
      transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion z)
        (incomingPositiveFrameClock x d n S hn D7 P i z v)
  frame_radius : ∀ (i j : (positiveFrameCover x d n S hn D7 P).Index)
      (z : physicalIncomingDisk) (v : V2),
    incomingPositiveFrameRadius x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (incomingDiskInDivisor x d S.completion z) v) =
      incomingPositiveFrameRadius x d n S hn D7 P i z v
  d7_projection : ∀ (i : Fin D7.charts.finite.size) (center : incomingCapBall),
    D7.charts.finite.index i = Sum.inr (Sum.inl center) → ∀ p : incomingCapBall,
    p.val ∈ D7.native.domain i ∧ D7.native.projection i p.val =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n p)
  d7_circle : ∀ (i : Fin D7.charts.finite.size) (center : incomingCapBall),
    D7.charts.finite.index i = Sum.inr (Sum.inl center) →
    ∀ (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r) (c : Circle)
      (hw : r • (c : ℂ) ∈ incomingNormalWindow z),
    D7.native.projection i (incomingNormalPoint z (r • (c : ℂ)) hw).val =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNormalPoint z (r • (nativeCircleMap n c : ℂ))
          (incoming_normal_circle_window n z r hr c hw))
  d7_arrow : ∀ (i j : Fin D7.charts.finite.size) (center center' : incomingCapBall),
    D7.charts.finite.index i = Sum.inr (Sum.inl center) →
    D7.charts.finite.index j = Sum.inr (Sum.inl center') →
    ∀ (z z' : physicalIncomingDisk) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
      (c c' : Circle) (hw : r • (c : ℂ) ∈ incomingNormalWindow z)
      (hw' : r' • (c' : ℂ) ∈ incomingNormalWindow z'),
    D7.native.projection i (incomingNormalPoint z (r • (c : ℂ)) hw).val =
      D7.native.projection j (incomingNormalPoint z' (r' • (c' : ℂ)) hw').val →
    r = r' ∧ nativeCircleMap n c = nativeCircleMap n c' ∧
    ∃ a : D7.native.Arrow,
      D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
      (incomingNormalPoint z (r • (c : ℂ)) hw).val ∈ D7.native.arrowDomain a ∧
      D7.native.arrow a (incomingNormalPoint z (r • (c : ℂ)) hw).val =
        (incomingNormalPoint z' (r' • (c' : ℂ)) hw').val ∧
      0 < LinearMap.det (D7.native.derivative a
        (incomingNormalPoint z (r • (c : ℂ)) hw).val).toLinearEquiv.toLinearMap
  angle_rotation : ∀ (alpha : ℝ) (z : ℂ),
    nativeComplexCover n ((Circle.exp alpha : ℂ) * z) =
      (Circle.exp ((n : ℝ) * alpha) : ℂ) * nativeComplexCover n z

/-- The incoming output is derived from the locked original input. -/
theorem actualIncomingClockData : IncomingClockData x d n S hn D7 P where
  quotient_square := incoming_frame_projection_square x d n S hn D7 P
  native_positive := incoming_native_basis_positive x d n S hn D7 P
  positive_change := incoming_to_bundle_basis_det_positive x d n S hn D7 P
  fixed_base := incoming_native_point_readback n
  radius_exists := incoming_circle_radius_exists
  actual_circle := incoming_actual_circle_clock n
  actual_radius := incoming_actual_circle_radius n
  degree := actual_incoming_circle_degree n
  same_positive_circle := incoming_actual_positive_circle_projection x d n S hn D7 P
  same_positive_radius := incoming_positive_circle_radius x d n S hn D7 P
  frame_clock := incoming_positive_frame_transition_clock x d n S hn D7 P
  frame_radius := incoming_positive_frame_transition_radius x d n S hn D7 P
  d7_projection := same_D7_incoming_projection x d n S hn D7
  d7_circle := same_D7_incoming_fixed_base_circle x d n S hn D7
  d7_arrow := same_D7_incoming_arrow_clock x d n S hn D7
  angle_rotation := native_angle_rotation n

#print axioms actualIncomingClockData
#print axioms incoming_same_positive_frame_degree
#print axioms incoming_actual_positive_circle_projection
#print axioms same_D7_incoming_angle_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
