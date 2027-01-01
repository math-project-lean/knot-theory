import P019OutgoingClock
import P019OutgoingClockQuotient
import P019ClockOutgoingDegree
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockD7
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

open SourceCapNativeTubeDiffeomorph SourceActualCapLocalNativeTube
open P019Clock
open KnotHolonomy.Dots.Development.ReferenceConnection

open Geometry.GG02.OutgoingFields809
open P019OutgoingClock P019OutgoingClockQuotient

/-- Exact coordinate and projection readback for a finite-selected outgoing slot of D7. -/
theorem same_D7_outgoing_readback (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (v : V4) (hv : v ∈ D7.native.domain i) :
    normalized809Coordinate x d n S hn (Sum.inl ⟨Sum.inr p, hm⟩) v ∈
        actual962NativeDomain x d n hn ⟨Sum.inr p, hm⟩ ∧
      D7.native.projection i v = actual962SameX x d n S hn ⟨Sum.inr p, hm⟩
        (normalized809Coordinate x d n S hn (Sum.inl ⟨Sum.inr p, hm⟩) v) := by
  have hv' : v ∈ (normalized809Family x d n S hn D7.charts.beta
      (D7.charts.finite.index i)).domain := by
    rw [D7.literal_domain i] at hv
    exact hv
  have h := normalized809_coordinate_readback x d n S hn D7.charts.beta
    (D7.charts.finite.index i) v hv'
  rw [hi] at h
  refine ⟨h.1, ?_⟩
  rw [D7.literal_projection]
  change (normalized809Family x d n S hn D7.charts.beta
    (D7.charts.finite.index i)).projection v = _
  rw [hi]
  exact h.2

/-- Actual full cap-chart parameter of an ordinary outgoing native chart point. -/
def nativeFullParameter (p : CapSurface x) (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (v : V4) (hv : v ∈ actual962NativeDomain x d n hn ⟨Sum.inr p, hm⟩) :
    CapFullChartDomain x d p :=
  (actual966_axis_chart_coordinates x d n hn p hm v hv.1).choose

theorem nativeFullParameter_map (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (v : V4) (hv : v ∈ actual962NativeDomain x d n hn ⟨Sum.inr p, hm⟩) :
    capFullChartMap x d n p (nativeFullParameter x d n hn p hm v hv) =
      actual962Chart x d n hn ⟨Sum.inr p, hm⟩ v :=
  (actual966_axis_chart_coordinates x d n hn p hm v hv.1).choose_spec.1

theorem nativeFullParameter_coordinates (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (v : V4) (hv : v ∈ actual962NativeDomain x d n hn ⟨Sum.inr p, hm⟩) :
    SourceCapHalfspaceModel.nativeCapModelCoordinates
      ((SourceCapFilledChartedSpace.capContractibleModelMap x d p
        (nativeFullParameter x d n hn p hm v hv).1).val,
        (nativeFullParameter x d n hn p hm v hv).2.val) = v :=
  (actual966_axis_chart_coordinates x d n hn p hm v hv.1).choose_spec.2

/-- The original cap chart parameter of the same finite-selected D7 point. -/
def registeredParameter (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (v : V4) (hv : v ∈ D7.native.domain i) : CapFullChartDomain x d p :=
  nativeFullParameter x d n hn p hm
    (normalized809Coordinate x d n S hn (Sum.inl ⟨Sum.inr p, hm⟩) v)
    (same_D7_outgoing_readback x d n S hn D7 i p hm hi v hv).1

/-- Actual normalized D7 coordinate obtained from a concrete original cap parameter. -/
def registeredCoordinate (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (a : CapFullChartDomain x d p) : V4 :=
  (normalized809Coordinate x d n S hn (Sum.inl ⟨Sum.inr p, hm⟩)).symm
    (SourceCapHalfspaceModel.nativeCapModelCoordinates
      ((SourceCapFilledChartedSpace.capContractibleModelMap x d p a.1).val, a.2.val))

/-- Re-entering the unchanged D7 chart recovers the exact concrete cap parameter. -/
theorem registeredParameter_of_coordinate (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (a : CapFullChartDomain x d p)
    (ha : registeredCoordinate x d n S hn p hm a ∈ D7.native.domain i) :
    registeredParameter x d n S hn D7 i p hm hi
      (registeredCoordinate x d n S hn p hm a) ha = a := by
  have hc := nativeFullParameter_coordinates x d n hn p hm
    (normalized809Coordinate x d n S hn (Sum.inl ⟨Sum.inr p, hm⟩)
      (registeredCoordinate x d n S hn p hm a))
    (same_D7_outgoing_readback x d n S hn D7 i p hm hi
      (registeredCoordinate x d n S hn p hm a) ha).1
  change SourceCapHalfspaceModel.nativeCapModelCoordinates
    ((SourceCapFilledChartedSpace.capContractibleModelMap x d p
      (registeredParameter x d n S hn D7 i p hm hi
        (registeredCoordinate x d n S hn p hm a) ha).1).val,
      (registeredParameter x d n S hn D7 i p hm hi
        (registeredCoordinate x d n S hn p hm a) ha).2.val) = _ at hc
  unfold registeredCoordinate at hc
  rw [ContinuousLinearEquiv.apply_symm_apply] at hc
  have hp := SourceCapHalfspaceModel.nativeCapModelCoordinates.injective hc
  apply Prod.ext
  · apply (SourceCapFilledChartedSpace.capContractibleModelMap_isOpenEmbedding x d p).injective
    exact Subtype.ext (congrArg Prod.fst hp)
  · exact Subtype.ext (congrArg Prod.snd hp)

def registeredBall (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (v : V4) (hv : v ∈ D7.native.domain i) : capAttachmentBall x d :=
  actual962PiecePoint x d n ⟨Sum.inr p, hm⟩
    (capFullChartMap x d n p (registeredParameter x d n S hn D7 i p hm hi v hv))

/-- D7's literal projection is the original physical outgoing inclusion. -/
theorem same_D7_outgoing_projection (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (v : V4) (hv : v ∈ D7.native.domain i) :
    D7.native.projection i v =
      outgoingInclusion x d S.completion (registeredBall x d n S hn D7 i p hm hi v hv) := by
  rw [(same_D7_outgoing_readback x d n S hn D7 i p hm hi v hv).2]
  unfold registeredBall registeredParameter
  rw [nativeFullParameter_map]
  rfl

/-- The cap point above is literally the branched projection read by the physical clock. -/
theorem registeredBall_value (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (v : V4) (hv : v ∈ D7.native.domain i) :
    (registeredBall x d n S hn D7 i p hm hi v hv).val =
      (projectionInTube x d n p (registeredParameter x d n S hn D7 i p hm hi v hv)).val.val := by
  have hd := (same_D7_outgoing_readback x d n S hn D7 i p hm hi v hv).1
  have hm' := (actual962_window_subset _ hn _ hd.2).2
  unfold registeredBall projectionInTube
  apply actual962_piece_point_val
  unfold registeredParameter
  rw [nativeFullParameter_map]
  exact hm'

/-- Concrete cap parameters re-enter the actual D7 domain without any assumed
projection/clock compatibility equation. -/
theorem same_D7_concrete_cap_projection (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (a : CapFullChartDomain x d p)
    (ha : registeredCoordinate x d n S hn p hm a ∈ D7.native.domain i) :
    D7.native.projection i (registeredCoordinate x d n S hn p hm a) =
      outgoingInclusion x d S.completion
        (registeredBall x d n S hn D7 i p hm hi (registeredCoordinate x d n S hn p hm a) ha) ∧
    (registeredBall x d n S hn D7 i p hm hi (registeredCoordinate x d n S hn p hm a) ha).val =
      (projectionInTube x d n p a).val.val := by
  refine ⟨same_D7_outgoing_projection x d n S hn D7 i p hm hi _ ha, ?_⟩
  rw [registeredBall_value, registeredParameter_of_coordinate]

/-- Actual outgoing D7 source, literal physical cap point, the same positive
quotient lift, and the positive-radius degree-n clock in one statement. -/
theorem same_D7_outgoing_positive_circle (P : GP03Data x d n S hn D7)
    (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) (c : Circle)
    (hdom : registeredCoordinate x d n S hn p hm
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c) ∈ D7.native.domain i) :
    let a := outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c
    let v := registeredCoordinate x d n S hn p hm a
    D7.native.projection i v = outgoingInclusion x d S.completion
      (registeredBall x d n S hn D7 i p hm hi v hdom) ∧
    (registeredBall x d n S hn D7 i p hm hi v hdom).val =
      (projectionInTube x d n p a).val.val ∧
    P019NormalOutgoingCalibration.outgoingPositiveQuotientEquiv x d n S hn D7 P z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
        (P019NormalOutgoingCalibration.outgoingPositiveFrameLift x d n S hn D7 P z (r • (c : ℂ)))) =
      r • (c : ℂ) ∧
    outgoingPositivePhysicalClock x d n S hn D7 P z p (projectionInTube x d n p a) =
      r • (nativeCircleMap n c : ℂ) ∧
    ‖outgoingPositivePhysicalClock x d n S hn D7 P z p (projectionInTube x d n p a)‖ = r := by
  obtain ⟨hproj, hval⟩ := same_D7_concrete_cap_projection x d n S hn D7 i p hm hi _ hdom
  exact ⟨hproj, hval,
    P019NormalOutgoingCalibration.outgoingPositiveFrameLift_coordinate x d n S hn D7 P z _,
    outgoing_actual_positive_circle x d n S hn D7 P p z hz r hr hR c,
    outgoing_actual_positive_radius x d n S hn D7 P p z hz r hr hR c⟩

/-- Same D7 point, same physical projection, and literal native degree-n clock. -/
theorem same_D7_outgoing_clock (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (v : V4) (hv : v ∈ D7.native.domain i) :
    physicalClock x d p
      (projectionInTube x d n p (registeredParameter x d n S hn D7 i p hm hi v hv)) =
      nativeComplexCover n
        (normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val) :=
  original_cap_projection_clock x d n p _

/-- The original D7 arrow relation preserves the physical native clock and its
radius; the witness is an actual positive arrow of the unchanged D7. -/
theorem same_D7_outgoing_arrow_clock
    (i j : Fin D7.charts.finite.size) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index j = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v w : V4) (hv : v ∈ D7.native.domain i) (hw : w ∈ D7.native.domain j)
    (same : D7.native.projection i v = D7.native.projection j w) :
    nativeComplexCover n (normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val) =
      nativeComplexCover n (normalComplexCLM (registeredParameter x d n S hn D7 j q hm' hj w hw).2.val) ∧
    ‖normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val‖ =
      ‖normalComplexCLM (registeredParameter x d n S hn D7 j q hm' hj w hw).2.val‖ ∧
    ∃ a : D7.native.Arrow,
      D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
      v ∈ D7.native.arrowDomain a ∧ D7.native.arrow a v = w ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  have hp := same_D7_outgoing_projection x d n S hn D7 i p hm hi v hv
  have hq := same_D7_outgoing_projection x d n S hn D7 j q hm' hj w hw
  have he : registeredBall x d n S hn D7 i p hm hi v hv =
      registeredBall x d n S hn D7 j q hm' hj w hw :=
    (outgoingInclusion_open x d S.completion).injective (hp.symm.trans (same.trans hq))
  have ht : (projectionInTube x d n p (registeredParameter x d n S hn D7 i p hm hi v hv)).val =
      (projectionInTube x d n q (registeredParameter x d n S hn D7 j q hm' hj w hw)).val := by
    apply Subtype.ext
    rw [← registeredBall_value, ← registeredBall_value]
    exact congrArg Subtype.val he
  have hc := physicalClock_same x d p q _ _ ht
  rw [original_cap_projection_clock, original_cap_projection_clock] at hc
  refine ⟨hc, ?_, ?_⟩
  · have hr := congrArg norm hc
    simpa only [nativeComplexCover_norm] using hr
  · apply D7.actual_positive_lift i j v w
    · simpa only [D7.literal_domain] using hv
    · simpa only [D7.literal_domain] using hw
    · simpa only [D7.literal_projection] using same

/-- On a punctured normal circle, equality of the literal native projections
is exactly an n-th-root rotation of the original normal coordinate. -/
theorem original_native_same_clock_rotation (m : ℕ) (z w : ℂ) (hz : z ≠ 0)
    (same : nativeComplexCover m z = nativeComplexCover m w) :
    ∃ u : Circle, w = (u : ℂ) * z ∧ u ^ m = 1 := by
  have hnorm : ‖w‖ = ‖z‖ := by
    have h := congrArg norm same
    simpa only [nativeComplexCover_norm] using h.symm
  have hu : ‖w / z‖ = 1 := by
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hz)]
  let u : Circle := ⟨w / z, by
    change dist (w / z) 0 = 1
    rw [dist_zero_right]
    exact hu⟩
  have he : w = (u : ℂ) * z := by
    change w = w / z * z
    exact (div_mul_cancel₀ w hz).symm
  have hne : nativeComplexCover m z ≠ 0 := by
    intro h
    have hh := nativeComplexCover_norm m z
    rw [h, norm_zero] at hh
    exact hz (norm_eq_zero.mp hh.symm)
  have hr := native_rotation m (u : ℂ) z (Circle.norm_coe u)
  rw [← he, ← same] at hr
  have hp : (u : ℂ) ^ m = 1 :=
    mul_right_cancel₀ hne (hr.symm.trans (one_mul _).symm)
  refine ⟨u, he, ?_⟩
  apply Circle.ext
  simpa only [Circle.coe_pow, Circle.coe_one] using hp

/-- Angle change on an actual outgoing D7 arrow is an n-th-root rotation;
no derivative of the branched map at its axis occurs in this statement. -/
theorem same_D7_outgoing_punctured_rotation
    (i j : Fin D7.charts.finite.size) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index j = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v w : V4) (hv : v ∈ D7.native.domain i) (hw : w ∈ D7.native.domain j)
    (same : D7.native.projection i v = D7.native.projection j w)
    (hz : normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val ≠ 0) :
    ∃ u : Circle,
      normalComplexCLM (registeredParameter x d n S hn D7 j q hm' hj w hw).2.val =
        (u : ℂ) * normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val ∧
      u ^ n = 1 :=
  original_native_same_clock_rotation n _ _ hz
    (same_D7_outgoing_arrow_clock x d n S hn D7 i j p q hm hm' hi hj v w hv hw same).1

/-- The clock law is evaluated on the supplied original arrow itself. -/
theorem actual_outgoing_arrow_clock
    (a : D7.native.Arrow) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index (D7.native.sourceChart a) = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index (D7.native.targetChart a) = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v : V4) (hv : v ∈ D7.native.arrowDomain a) :
    let b := registeredParameter x d n S hn D7 (D7.native.sourceChart a) p hm hi v
      (D7.native.arrowDomain_subset a hv)
    let b' := registeredParameter x d n S hn D7 (D7.native.targetChart a) q hm' hj
      (D7.native.arrow a v) (D7.native.arrow_mem a v hv)
    nativeComplexCover n (normalComplexCLM b.2.val) = nativeComplexCover n (normalComplexCLM b'.2.val) ∧
    ‖normalComplexCLM b.2.val‖ = ‖normalComplexCLM b'.2.val‖ ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  have h := same_D7_outgoing_arrow_clock x d n S hn D7
    (D7.native.sourceChart a) (D7.native.targetChart a) p q hm hm' hi hj v (D7.native.arrow a v)
    (D7.native.arrowDomain_subset a hv) (D7.native.arrow_mem a v hv)
    (D7.native.arrow_projection a v hv).symm
  exact ⟨h.1, h.2.1, D7.laws.arrow_orientation a v hv⟩

/-- The angular factor of the supplied original punctured D7 arrow is an n-th
root of unity in the actual native cap coordinate. -/
theorem actual_outgoing_arrow_punctured_rotation
    (a : D7.native.Arrow) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index (D7.native.sourceChart a) = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index (D7.native.targetChart a) = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v : V4) (hv : v ∈ D7.native.arrowDomain a)
    (hz : normalComplexCLM
      (registeredParameter x d n S hn D7 (D7.native.sourceChart a) p hm hi v
        (D7.native.arrowDomain_subset a hv)).2.val ≠ 0) :
    ∃ u : Circle,
      normalComplexCLM
        (registeredParameter x d n S hn D7 (D7.native.targetChart a) q hm' hj
          (D7.native.arrow a v) (D7.native.arrow_mem a v hv)).2.val =
        (u : ℂ) * normalComplexCLM
          (registeredParameter x d n S hn D7 (D7.native.sourceChart a) p hm hi v
            (D7.native.arrowDomain_subset a hv)).2.val ∧ u ^ n = 1 :=
  original_native_same_clock_rotation n _ _ hz
    (actual_outgoing_arrow_clock x d n S hn D7 a p q hm hm' hi hj v hv).1

#print axioms registeredParameter_of_coordinate
#print axioms same_D7_concrete_cap_projection
#print axioms same_D7_outgoing_positive_circle
#print axioms same_D7_outgoing_projection
#print axioms registeredBall_value
#print axioms same_D7_outgoing_clock
#print axioms same_D7_outgoing_arrow_clock
#print axioms same_D7_outgoing_punctured_rotation
#print axioms actual_outgoing_arrow_clock
#print axioms actual_outgoing_arrow_punctured_rotation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockD7
