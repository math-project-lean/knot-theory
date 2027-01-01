import P019ClockIncoming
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

/-- Exact finite-selected incoming slot of the unchanged D7. -/
theorem same_D7_incoming_chart (i : Fin D7.charts.finite.size) (center : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center)) :
    D7.charts.chart i = incoming949Chart x d n S hn center := by
  change normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i) = _
  rw [hi]
  rfl

/-- The ordinary open inclusion inverse evaluates to the literal original ball point. -/
theorem incoming_projection_ball_readback (center p : incomingCapBall) :
    incoming949Projection x d n S center p.val =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n p) := by
  unfold incoming949Projection
  apply congrArg (fun q => Geometry.GP942.Rescue809.incomingInclusion x d S.completion
    (incomingNativeBallMap n q))
  apply Subtype.ext
  apply (incoming949_chart_exact center).2.2
  rw [(incoming949_chart_exact center).1]
  exact p.property

/-- The clock readout below is attached to D7's literal projection, on its actual domain. -/
theorem same_D7_incoming_projection (i : Fin D7.charts.finite.size) (center : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center)) (p : incomingCapBall) :
    p.val ∈ D7.native.domain i ∧
      D7.native.projection i p.val =
        Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n p) := by
  constructor
  · rw [D7.literal_domain i, same_D7_incoming_chart x d n S hn D7 i center hi]
    change p.val ∈ (incoming863InverseChart center).source
    rw [(incoming949_chart_exact center).1]
    exact p.property
  · rw [D7.literal_projection i, same_D7_incoming_chart x d n S hn D7 i center hi]
    exact incoming_projection_ball_readback x d n S center p

/-- Same original quotient coordinate, actual D7 source point, literal native projection,
and its positive radius and degree-n normal clock. -/
theorem same_D7_incoming_circle (i : Fin D7.charts.finite.size) (center : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center))
    (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r) (c : Circle)
    (hwin : r • (c : ℂ) ∈ incomingNormalWindow z) :
    incomingNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z)
        (incomingNormalFrameLift x d n S z (r • (c : ℂ)))) = r • (c : ℂ) ∧
    (incomingNormalPoint z (r • (c : ℂ)) hwin).val ∈ D7.native.domain i ∧
    D7.native.projection i (incomingNormalPoint z (r • (c : ℂ)) hwin).val =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hwin)) ∧
    incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hwin)).val =
      r • (nativeCircleMap n c : ℂ) ∧
    ‖incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hwin)).val‖ = r := by
  obtain ⟨hdom,hproj⟩ := same_D7_incoming_projection x d n S hn D7 i center hi
    (incomingNormalPoint z (r • (c : ℂ)) hwin)
  exact ⟨incoming_quotient_circle_readback x d n S z r c, hdom, hproj,
    incoming_actual_circle_clock n z r hr c hwin,
    incoming_actual_circle_radius n z r hr c hwin⟩

/-- All such clock circles are non-axis points of the literal physical incoming cap. -/
theorem incoming_circle_non_axis (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (c : Circle) (hwin : r • (c : ℂ) ∈ incomingNormalWindow z) :
    incomingNormalPoint z (r • (c : ℂ)) hwin ∉ incomingCapDivisor := by
  intro h
  have hz := (incomingNormalCoordinate_zero_iff _).mpr h
  rw [incomingNormalPoint_coordinate] at hz
  have hnz : (r • (c : ℂ)) ≠ 0 := smul_ne_zero (ne_of_gt hr) (Circle.coe_ne_zero c)
  exact hnz hz

/-- Equality along the original D7 projection fixes the physical radius and its
native phase. The conclusion is evaluated on the actual cap points. -/
theorem same_D7_incoming_arrow_clock
    (i j : Fin D7.charts.finite.size) (center center' : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center))
    (hj : D7.charts.finite.index j = Sum.inr (Sum.inl center'))
    (z z' : physicalIncomingDisk) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (c c' : Circle)
    (hw : r • (c : ℂ) ∈ incomingNormalWindow z)
    (hw' : r' • (c' : ℂ) ∈ incomingNormalWindow z')
    (same : D7.native.projection i (incomingNormalPoint z (r • (c : ℂ)) hw).val =
      D7.native.projection j (incomingNormalPoint z' (r' • (c' : ℂ)) hw').val) :
    r = r' ∧ nativeCircleMap n c = nativeCircleMap n c' ∧
    ∃ a : D7.native.Arrow,
      D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
      (incomingNormalPoint z (r • (c : ℂ)) hw).val ∈ D7.native.arrowDomain a ∧
      D7.native.arrow a (incomingNormalPoint z (r • (c : ℂ)) hw).val =
        (incomingNormalPoint z' (r' • (c' : ℂ)) hw').val ∧
      0 < LinearMap.det (D7.native.derivative a
        (incomingNormalPoint z (r • (c : ℂ)) hw).val).toLinearEquiv.toLinearMap := by
  let p := incomingNormalPoint z (r • (c : ℂ)) hw
  let q := incomingNormalPoint z' (r' • (c' : ℂ)) hw'
  obtain ⟨hdi,hpi⟩ := same_D7_incoming_projection x d n S hn D7 i center hi p
  obtain ⟨hdj,hpj⟩ := same_D7_incoming_projection x d n S hn D7 j center' hj q
  have hpq : incomingNativeBallMap n p = incomingNativeBallMap n q :=
    (incomingInclusion_open x d S.completion).injective (hpi.symm.trans (same.trans hpj))
  have hc := congrArg (fun v : incomingCapBall => incomingNormalCoordinate v.val) hpq
  change incomingNormalCoordinate (incomingNativeBallMap n
    (incomingNormalPoint z (r • (c : ℂ)) hw)).val =
    incomingNormalCoordinate (incomingNativeBallMap n
    (incomingNormalPoint z' (r' • (c' : ℂ)) hw')).val at hc
  rw [incoming_actual_circle_clock n z r hr c hw,
    incoming_actual_circle_clock n z' r' hr' c' hw'] at hc
  have hrr : r = r' := by
    have hh := congrArg norm hc
    simpa only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos hr'] using hh
  have hphase : nativeCircleMap n c = nativeCircleMap n c' := by
    apply Circle.ext
    have hh := congrArg (fun v : ℂ => (r⁻¹ : ℝ) • v) hc
    rw [← hrr] at hh
    simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul] using hh
  refine ⟨hrr,hphase,?_⟩
  apply D7.actual_positive_lift i j p.val q.val
  · simpa only [D7.literal_domain] using hdi
  · simpa only [D7.literal_domain] using hdj
  · simpa only [D7.literal_projection] using same

#print axioms same_D7_incoming_circle
#print axioms incoming_circle_non_axis
#print axioms same_D7_incoming_arrow_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
