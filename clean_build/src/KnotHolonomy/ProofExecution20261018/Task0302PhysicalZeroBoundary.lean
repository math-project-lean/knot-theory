import KnotHolonomy.ProofExecution20261018.Task0302CapTwoSuffixFiber

/-! Actual physical0 boundary cover and noncap2 boundary/core north exclusion.
All intervals, carrier points, raw(-epsilon), and ordered Gauss maps are original. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.PhysicalZeroBoundary
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.DiagramEquivalence
open OrientedCrossingSmoothing OrientedSmoothingClockOrder
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCircles DoubleTwistSeifertSourcePieces DoubleTwistSeifertPermutation
open DoubleTwistSeifertGlobalBridgeCut DoubleTwistSeifertGlobalFilling
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertOuterPlanarCarrier DoubleTwistCrossingIndex
open BoundaryGauss BowlConnector StemRemoval OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

private def coveredZero (w : PositiveCarrier m hm) : Prop :=
  (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) ∈
    outerOldImage m hm 2 ∪ outerOldImage m hm 3 ∨
  ∃ a : Fin 4, (a = 1 ∨ a = 2 ∨ a = 3) ∧ ∃ y : ℝ,
    y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2) ∧
    w = bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y))

private theorem boundary_projection (z : Circle) :
    (fun j : Fin 2 => (bowlInclusion m hm (bowlBoundaryCircle m hm z) :
      DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) = actualSeifertCircle m hm none z := by
  change PlanarLift.projection (bowlBoundaryCircle m hm z :
    DoubleTwistSeifertNegativeBowl.Space) = _
  rw [bowlBoundaryCircle_ambient, PlanarLift.projection_lift]

private theorem piece_coordinates (i : Fin 8) (v : ℝ)
    (hv : v ∈ Icc 0 ((data m hm).length i)) :
    actualSeifertCircle m hm none
      (Circle.exp (omega m hm * ((data m hm).clock i.val + v))) =
    EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) ((data m hm).arc i v) := by
  have he := congrArg (fun q : EuclideanSpace ℝ (Fin 2) =>
      EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) q)
    ((data m hm).circleCurve_scaled_exp_arc i v hv)
  simpa only [actualSeifertCircle, Function.comp_apply, euclideanCircle,
    planeCoordinatesDiffeomorph_apply, omega] using he

private theorem old_piece_coveredZero (a : Fin 4) (ha : a = 2 ∨ a = 3)
    (v : ℝ) (hv : v ∈ Icc 0 ((data m hm).length (finProdFinEquiv (a, (0 : Fin 2))))) :
    coveredZero m hm (bowlInclusion m hm (bowlBoundaryCircle m hm
      (Circle.exp (omega m hm * ((data m hm).clock (finProdFinEquiv (a, (0 : Fin 2))).val + v))))) := by
  have he := piece_coordinates m hm (finProdFinEquiv (a, (0 : Fin 2))) v hv
  rw [data_old_arc] at he
  have hvold : v ∈ Icc 0 (oldArcLength m (globalCycleDart m hm a)) := by
    simpa only [data_old_length] using hv
  have hmem : actualSeifertCircle m hm none
      (Circle.exp (omega m hm * ((data m hm).clock (finProdFinEquiv (a, (0 : Fin 2))).val + v))) ∈
      oldArc m (globalCycleDart m hm a) '' Icc 0 1 := by
    rw [← normalizedOldArc_coordinate_image]
    exact ⟨v, hvold, he.symm⟩
  unfold coveredZero
  left
  rw [boundary_projection]
  rcases ha with rfl | rfl
  · exact Or.inl hmem
  · exact Or.inr hmem

private theorem cap_piece_coveredZero (a : Fin 4) (ha : a = 1 ∨ a = 2 ∨ a = 3)
    (v : ℝ) (hv : v ∈ Icc 0 ((data m hm).length (portIndex a))) :
    coveredZero m hm (bowlInclusion m hm (bowlBoundaryCircle m hm
      (Circle.exp (omega m hm * ((data m hm).clock (portIndex a).val + v))))) := by
  let z := Circle.exp (omega m hm * ((data m hm).clock (portIndex a).val + v))
  have he := piece_coordinates m hm (portIndex a) v hv
  rw [data_port_arc] at he
  have hvcap : v ∈ Icc 0 (capArcLength m (portDart m hm a)) := by
    simpa only [data_port_length] using hv
  have hmem : actualSeifertCircle m hm none z ∈
      capArc m (portDart m hm a) ''
        Icc (-portalTime m (portDart m hm a).1) (portalTime m (portDart m hm a).1) := by
    rw [← normalizedCapArc_coordinate_image]
    exact ⟨v, hvcap, he.symm⟩
  obtain ⟨t, ht, htpoint⟩ := hmem
  let y := portDirection m hm a * t
  have hscale : |portDirection m hm a| * portalTime m (portDart m hm a).1 =
      3 * endRadius m hm a / 2 := by
    have hp := portalTime_scaled_abs m (portDart m hm a).1
    rw [abs_mul, abs_of_pos (portalTime_pos m (portDart m hm a).1)] at hp
    exact hp
  have habs : |y| ≤ 3 * endRadius m hm a / 2 := by
    change |portDirection m hm a * t| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)).trans_eq hscale
  have hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2) := by
    have hh := abs_le.mp habs
    constructor <;> linarith [hh.1, hh.2]
  have hinterval : y ∈ portInterval m hm a := by
    change -(3 * endRadius m hm a / 2) ≤ y ∧ y ≤ 3 * endRadius m hm a / 2
    exact abs_le.mp habs
  have hparam : portParameter m hm a y = t := by
    change (portDirection m hm a * t) / portDirection m hm a = t
    exact (div_eq_iff (portDirection_ne_zero m hm a)).2 (mul_comm _ _)
  have hgraph : PlanarLift.projection (portGraph m hm a y) =
      actualCap m (portDart m hm a).1
        (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := by
    ext j
    fin_cases j <;> rfl
  have hport : actualSeifertCircle m hm none (portSource m hm a y) =
      actualCap m (portDart m hm a).1
        (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := by
    have hp := (congrArg PlanarLift.projection (portSource_closed_eq m hm a y hinterval)).trans hgraph
    simpa only [spatialCurve, PlanarLift.projection_lift] using hp
  have hsame : actualSeifertCircle m hm none z =
      actualSeifertCircle m hm none (portSource m hm a y) := by
    calc
      _ = capArc m (portDart m hm a) t := htpoint.symm
      _ = capArc m (portDart m hm a) (portParameter m hm a y) := by rw [hparam]
      _ = actualCap m (portDart m hm a).1
          (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := capArc_portParameter m hm a y
      _ = actualSeifertCircle m hm none (portSource m hm a y) := hport.symm
  unfold coveredZero
  right
  refine ⟨a, ha, y, hy, ?_⟩
  apply Subtype.ext
  change (bowlBoundaryCircle m hm z : DoubleTwistSeifertNegativeBowl.Space) =
    (bowlBoundaryCircle m hm (portSource m hm a y) : DoubleTwistSeifertNegativeBowl.Space)
  rw [bowlBoundaryCircle_ambient, bowlBoundaryCircle_ambient]
  change ![(actualSeifertCircle m hm none z) 0, (actualSeifertCircle m hm none z) 1, 0] =
    ![(actualSeifertCircle m hm none (portSource m hm a y)) 0,
      (actualSeifertCircle m hm none (portSource m hm a y)) 1, 0]
  rw [hsame]

private theorem clock_piece_coveredZero (i : Fin 8)
    (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) (τ : ℝ)
    (hτ : τ ∈ Icc ((data m hm).clock i.val) ((data m hm).clock (i.val + 1))) :
    coveredZero m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp (omega m hm * τ)))) := by
  let v := τ - (data m hm).clock i.val
  have hc : (data m hm).clock (i.val + 1) = (data m hm).clock i.val + (data m hm).length i := by
    rw [(data m hm).clock_succ, (data m hm).lengthAt_eq i.val i.isLt]
  have hv : v ∈ Icc 0 ((data m hm).length i) := by
    dsimp only [v]
    constructor <;> linarith [hτ.1, hτ.2, hc]
  have he : τ = (data m hm).clock i.val + v := by dsimp only [v]; ring
  rw [he]
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact cap_piece_coveredZero m hm 1 (Or.inl rfl) v hv
  · exact old_piece_coveredZero m hm 2 (Or.inl rfl) v hv
  · exact cap_piece_coveredZero m hm 2 (Or.inr (Or.inl rfl)) v hv
  · exact old_piece_coveredZero m hm 3 (Or.inr rfl) v hv
  · exact cap_piece_coveredZero m hm 3 (Or.inr (Or.inr rfl)) v hv

private theorem bounded_clock_coveredZero (τ : ℝ)
    (hτ : τ ∈ Icc ((data m hm).clock 3) ((data m hm).clock 8)) :
    coveredZero m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp (omega m hm * τ)))) := by
  by_cases h4 : τ ≤ (data m hm).clock 4
  · exact clock_piece_coveredZero m hm 3 (Or.inl rfl) τ ⟨hτ.1, h4⟩
  · by_cases h5 : τ ≤ (data m hm).clock 5
    · exact clock_piece_coveredZero m hm 4 (Or.inr (Or.inl rfl)) τ ⟨(lt_of_not_ge h4).le, h5⟩
    · by_cases h6 : τ ≤ (data m hm).clock 6
      · exact clock_piece_coveredZero m hm 5 (Or.inr (Or.inr (Or.inl rfl))) τ ⟨(lt_of_not_ge h5).le, h6⟩
      · by_cases h7 : τ ≤ (data m hm).clock 7
        · exact clock_piece_coveredZero m hm 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) τ
            ⟨(lt_of_not_ge h6).le, h7⟩
        · exact clock_piece_coveredZero m hm 7 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) τ
            ⟨(lt_of_not_ge h7).le, hτ.2⟩

private theorem portClock_bounds (a : Fin 4) :
    portClock m hm a 0 ∈ Icc ((data m hm).clock (portIndex a).val)
      ((data m hm).clock ((portIndex a).val + 1)) := by
  have hP := portalTime_pos m (portDart m hm a).1
  have hC := (capArcClock_strictMono m (portDart m hm a)).monotone
  have hlo : 0 ≤ capArcClock m (portDart m hm a) 0 := by
    simpa only [capArcClock_base] using hC (show -portalTime m (portDart m hm a).1 ≤ 0 by linarith)
  have hhi : capArcClock m (portDart m hm a) 0 ≤ capArcLength m (portDart m hm a) := hC hP.le
  have hc := (data m hm).clock_succ (portIndex a).val
  rw [(data m hm).lengthAt_eq (portIndex a).val (portIndex a).isLt, data_port_length] at hc
  unfold portClock
  simp only [portParameter, zero_div]
  constructor <;> linarith

private theorem affine_suffix_coveredZero (u : unitInterval) :
    coveredZero m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp
      ((1 - (u : ℝ)) * portAngle m hm 3 0 + (u : ℝ) * portAngle m hm 1 0)))) := by
  have harg : (1 - (u : ℝ)) * portAngle m hm 3 0 + (u : ℝ) * portAngle m hm 1 0 =
      omega m hm * ((1 - (u : ℝ)) * portClock m hm 3 0 + (u : ℝ) * portClock m hm 1 0) := by
    unfold portAngle
    ring
  rw [harg]
  have h1 := portClock_bounds m hm 1
  have h3 := portClock_bounds m hm 3
  change (data m hm).clock 3 ≤ portClock m hm 1 0 ∧ portClock m hm 1 0 ≤ (data m hm).clock 4 at h1
  change (data m hm).clock 7 ≤ portClock m hm 3 0 ∧ portClock m hm 3 0 ≤ (data m hm).clock 8 at h3
  have h13 : portClock m hm 1 0 ≤ portClock m hm 3 0 :=
    h1.2.trans (((data m hm).clock_mono (show 4 ≤ 7 by decide)).trans h3.1)
  have hu : (1 - (u : ℝ)) * portClock m hm 3 0 + (u : ℝ) * portClock m hm 1 0 ∈
      Icc (portClock m hm 1 0) (portClock m hm 3 0) := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr h13)]
    · nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr h13)]
  exact bounded_clock_coveredZero m hm _ ⟨h1.1.trans hu.1, hu.2.trans h3.2⟩

/-- Actual physical0 closed boundary clocks: only old2/old3 and fullclosed caps1/2/3. -/
theorem boundaryCoreLoop_physicalZero_boundary_cover (s : unitInterval) (hs : boundaryClock s) :
    let w := boundaryCoreLoop m hm 0 s
    (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) ∈
      outerOldImage m hm 2 ∪ outerOldImage m hm 3 ∨
    ∃ a : Fin 4, (a = 1 ∨ a = 2 ∨ a = 3) ∧ ∃ y : ℝ,
      y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2) ∧
      w = bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) := by
  change coveredZero m hm (boundaryCoreLoop m hm 0 s)
  have h00 : physicalEnd (0 : Fin 2) 0 = 1 := rfl
  have h01 : physicalEnd (0 : Fin 2) 1 = 3 := rfl
  let A := (boundaryArc m hm 0 0 0 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm 0
  let B := (boundaryArc m hm 0 1 0 0).map (bowlInclusion m hm).continuous
  rcases hs with hs | hs
  · let u : unitInterval := ⟨2 * (s : ℝ), by constructor <;> linarith [s.property.1]⟩
    have he : boundaryCoreLoop m hm 0 s = A u := by
      calc
        _ = (A.trans (C.trans B)).extend (s : ℝ) := ((A.trans (C.trans B)).extend_extends' s).symm
        _ = A.extend (2 * (s : ℝ)) := Path.extend_trans_of_le_half A (C.trans B) hs
        _ = A u := Path.extend_apply A u.property
    rw [he]
    change coveredZero m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp
      ((1 - (u : ℝ)) * portAngle m hm (physicalEnd 0 0) 0 +
        (u : ℝ) * portAngle m hm (physicalEnd 0 0) 0))))
    rw [h00]
    have hangle : (1 - (u : ℝ)) * portAngle m hm 1 0 + (u : ℝ) * portAngle m hm 1 0 =
        portAngle m hm 1 0 := by ring
    rw [hangle]
    right
    refine ⟨1, Or.inl rfl, 0, ?_, rfl⟩
    constructor <;> linarith [endRadius_pos m hm (1 : Fin 4)]
  · let u : unitInterval := ⟨4 * (s : ℝ) - 3, by constructor <;> linarith [s.property.2]⟩
    have he : boundaryCoreLoop m hm 0 s = B u := by
      calc
        _ = (A.trans (C.trans B)).extend (s : ℝ) := ((A.trans (C.trans B)).extend_extends' s).symm
        _ = (C.trans B).extend (2 * (s : ℝ) - 1) :=
          Path.extend_trans_of_half_le A (C.trans B) (by linarith)
        _ = B.extend (2 * (2 * (s : ℝ) - 1) - 1) :=
          Path.extend_trans_of_half_le C B (by linarith)
        _ = B.extend (4 * (s : ℝ) - 3) := by congr 1; ring
        _ = B u := Path.extend_apply B u.property
    rw [he]
    change coveredZero m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp
      ((1 - (u : ℝ)) * portAngle m hm (physicalEnd 0 1) 0 +
        (u : ℝ) * portAngle m hm (physicalEnd 0 0) 0))))
    rw [h01, h00]
    exact affine_suffix_coveredZero m hm u

private theorem cap13_carrier_y_lower (a : Fin 4) (ha : a = 1 ∨ a = 3)
    (y : ℝ) (hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2)) :
    -3 / 128 ≤ (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) :
      DoubleTwistSeifertPositiveBandSurface.Space) 1 := by
  have hbox : endBox m hm a = 0 := by
    rw [endBox_eq_vector]
    rcases ha with rfl | rfl <;> norm_num
  have hY : portY m hm a = 0 := by
    change physicalTranslation m (endBox m hm a) 1 = 0
    rw [hbox]
    norm_num [physicalTranslation]
  have hinterval : y ∈ portInterval m hm a := by
    change -(3 * endRadius m hm a / 2) ≤ y ∧ y ≤ 3 * endRadius m hm a / 2
    constructor <;> linarith [hy.1, hy.2]
  have hpoint : (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) :
      DoubleTwistSeifertPositiveBandSurface.Space) = portGraph m hm a y := by
    change (bowlBoundaryCircle m hm (portSource m hm a y) :
      DoubleTwistSeifertNegativeBowl.Space) = portGraph m hm a y
    rw [bowlBoundaryCircle_ambient]
    simpa only [DoubleTwistSeifertGlobalBridgeCut.spatialCurve] using
      portSource_closed_eq m hm a y hinterval
  rw [hpoint]
  change -3 / 128 ≤ portY m hm a + y
  rw [hY]
  linarith [hy.1, endRadius_upper m hm a]

private theorem cap13_normal_y_upper (w : PositiveCarrier m hm) :
    positiveUnitNormal m hm w 1 ≤ 1 := by
  have hu : (positiveUnitNormal m hm w 0)^2 + (positiveUnitNormal m hm w 1)^2 +
      (positiveUnitNormal m hm w 2)^2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_succ, pow_two, add_assoc] using
      positiveUnitNormal_dotProduct_unit m hm w
  nlinarith [sq_nonneg (positiveUnitNormal m hm w 0),
    sq_nonneg (positiveUnitNormal m hm w 2), sq_nonneg (positiveUnitNormal m hm w 1 - 1)]

private theorem cap13_raw_avoid (a : Fin 4) (ha : a = 1 ∨ a = 3)
    (y : ℝ) (hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2))
    (ε : ℝ) (hε : ε ∈ Ioo 0 1) (u : unitInterval) :
    let D := r3ToE3 (portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y))))
    D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1] := by
  let w := bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y))
  let N := positiveUnitNormal m hm w
  let F := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
  let D := r3ToE3 F - r3ToE3 (rawNormalOffset m hm (-ε) w)
  change D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1]
  have hw : -3 / 128 ≤ (w : DoubleTwistSeifertPositiveBandSurface.Space) 1 :=
    cap13_carrier_y_lower m hm a ha y hy
  have hN : N 1 ≤ 1 := cap13_normal_y_upper m hm w
  have hmul : 0 ≤ ε * (1 - N 1) := mul_nonneg hε.1.le (by linarith)
  have hraw : -2 < rawNormalOffset m hm (-ε) w 1 := by
    change -2 < (w : DoubleTwistSeifertPositiveBandSurface.Space) 1 + (-ε) * N 1
    nlinarith [hw, hε.2, hmul]
  have hFy : F 1 = -2 := (PortTwoCore.portTwoRemoved_physicalCore1_halfplane m hm u).2.1
  have hDy : D 1 < 0 := by
    change F 1 - rawNormalOffset m hm (-ε) w 1 < 0
    rw [hFy]
    linarith
  have hne : D ≠ 0 := by
    intro hz
    have hz1 : D 1 = 0 := by rw [hz]; rfl
    linarith
  refine ⟨hne, ?_⟩
  intro he
  have hs : ‖D‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne)
  have h1 : ‖D‖⁻¹ * D 1 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
    simpa using hh
  have hz1 : D 1 = 0 := (mul_eq_zero.mp h1).resolve_left hs
  linarith

/- Private old2/old3 fragment for insertion inside PhysicalZeroBoundary.
   No import, namespace, options, public theorem or audit command belongs here. -/
open SmoothTwistBox DoubleTwistLayout TwistCrossings
open DoubleTwistCurve DoubleTwistIntervals DoubleTwistPieceData DoubleTwistProjection
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation

private theorem old23_raw_affine (r : Fin 9) (v : ℝ) (hr : v ∈ runInterval m r)
    (hg : affineRunGate m r v) :
    rawProjected m v = fun j : Fin 2 => runAffine m r v j.castSucc := by
  rw [rawProjected, Function.comp_apply,
    DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r v hr,
    runPoint_eq_affine_of_gate m r v hg] <;> rfl

private theorem old23_raw_corner_chamber (i : Fin 8) (v : ℝ)
    (hi : v ∈ cornerInterval m i) : rawProjected m v ∈ cornerChamber m i := by
  have hu : |v - cornerTime m i| ≤ radius := by
    apply abs_le.mpr
    constructor <;> have hl := hi.1 <;> have hh := hi.2 <;>
      dsimp [cornerStart, cornerEnd] at hl hh <;> linarith
  have hp := polygonCorner_mem_chamber m i (v - cornerTime m i) hu
  have hc : cornerComposition m (polygonCorner m i (v - cornerTime m i)) ∈ cornerChamber m i := by
    rw [cornerComposition_on_chamber m i _ hp]
    exact cornerHomeomorph_mapsTo_chamber m i hp
  rw [cornerComposition_polygon m i _ hu] at hc
  rw [rawProjected, Function.comp_apply,
    DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i v hi]
  exact hc

private theorem old23_first_sheet_bounds (p j : Fin 2) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) (firstCut m hm)) :
    rawProjected m (traversalClock m (physicalBoxTraversal p j) s) 1 =
        physicalTranslation m p 1 + strandSign j * cosineCoordinate m s ∧
      0 < cosineCoordinate m s ∧ cosineCoordinate m s ≤ 1 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf := firstCut_bounds m hm
  have hs' : s ∈ Icc (0 : ℝ) (2 * (m : ℝ)) :=
    ⟨hs.1, by linarith [hs.2, hf.2]⟩
  have hc := firstSheet_cosine_bounds m hm s hs
  have hR : 0 < firstR m hm := targetRadius_pos _ _
  refine ⟨?_, ?_, hc.2⟩
  · exact congrFun (rawProjected_traversal_eq_physicalSheetPoint m p j s hs') 1
  · linarith [hc.1]

private theorem old23_raw_two_axis (v : ℝ)
    (hv : v ∈ Icc (4 * width m + 13 - firstCut m hm)
      (5 * width m + 25 + firstCut m hm))
    (hy : rawProjected m v 1 = -2) : rawProjected m v 0 = -2 := by
  have hf := firstCut_bounds m hm
  have hW := width_ge_two m
  have hP : period m = 8 * width m + 50 := rfl
  have ht : v ∈ Icc (0 : ℝ) (period m) := by
    constructor <;> linarith [hv.1, hv.2, hf.2]
  rcases source_interval_cover_closed m v ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · have hlo := hr.1
    have hhi := hr.2
    fin_cases r <;>
      norm_num [runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at hlo hhi
    · linarith [hv.1, hf.2]
    · linarith [hv.1, hf.2]
    · by_cases hg : 4 * width m + 13 ≤ v
      · have hgate : affineRunGate m 2 v := Or.inl hg
        rw [old23_raw_affine m 2 v hr hgate] at hy
        norm_num [runAffine] at hy
      · let s := 4 * width m + 13 - v
        have hs : s ∈ Icc (0 : ℝ) (firstCut m hm) :=
          ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [hv.1]⟩
        have he : traversalClock m (physicalBoxTraversal 0 1) s = v := by
          norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
        have hb := old23_first_sheet_bounds m hm 0 1 s hs
        rw [he] at hb
        norm_num [physicalTranslation, strandSign] at hb
        linarith [hb.1, hb.2.2]
    · rw [old23_raw_affine m 3 v hr (by trivial)]
      norm_num [runAffine]
    · by_cases hg : v ≤ 5 * width m + 25
      · have hgate : affineRunGate m 4 v := Or.inl hg
        rw [old23_raw_affine m 4 v hr hgate] at hy
        norm_num [runAffine] at hy
      · let s := v - 5 * width m - 25
        have hs : s ∈ Icc (0 : ℝ) (firstCut m hm) :=
          ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [hv.2]⟩
        have he : traversalClock m (physicalBoxTraversal 1 1) s = v := by
          norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
        have hb := old23_first_sheet_bounds m hm 1 1 s hs
        rw [he] at hb
        norm_num [physicalTranslation, strandSign] at hb
        linarith [hb.1, hb.2.1]
    · linarith [hv.2, hf.2]
    · linarith [hv.2, hf.2]
    · linarith [hv.2, hf.2]
    · linarith [hv.2, hf.2]
  · have hlo := hi.1
    have hhi := hi.2
    have hb := abs_lt.mp (old23_raw_corner_chamber m i v hi (1 : Fin 2))
    fin_cases i <;>
      norm_num [cornerStart, cornerEnd, cornerTime, cornerPoint, radius] at hlo hhi hb
    all_goals linarith [hv.1, hv.2, hf.2]

private theorem old23_two_axis (q : DoubleTwistSeifertOuterPlanarCarrier.Plane)
    (hq : q ∈ outerOldImage m hm (2 : Fin 4)) (hy : q 1 = -2) : q 0 = -2 := by
  rw [outerOldImage_eq_clock_image] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  rw [outerOld_start_clock, outerOld_end_clock] at hv
  norm_num at hv
  have hf := firstCut_bounds m hm
  have hW := width_ge_two m
  have hP : period m = 8 * width m + 50 := rfl
  have ht : v ∈ Icc (0 : ℝ) (period m) := by
    constructor <;> linarith [hv.1, hv.2, hf.2]
  rw [clockCurve_eq_raw_Icc m v ht] at hy ⊢
  exact old23_raw_two_axis m hm v ⟨by linarith [hv.1], hv.2⟩ hy

private theorem old23_raw_three_y (v : ℝ)
    (hv : v ∈ Icc (3 * width m + 9 - firstCut m hm)
      (4 * width m + 13 - lastCut m hm)) : -2 < rawProjected m v 1 := by
  have hf := firstCut_bounds m hm
  have hl := lastCut_bounds m hm
  have hW := width_ge_two m
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hwm : width m = 2 * (m : ℝ) + 2 := rfl
  by_cases hhead : v ≤ 3 * width m + 9
  · let s := 3 * width m + 9 - v
    have hs : s ∈ Icc (0 : ℝ) (firstCut m hm) :=
      ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [hv.1]⟩
    have he : traversalClock m (physicalBoxTraversal 1 0) s = v := by
      norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
    have hb := old23_first_sheet_bounds m hm 1 0 s hs
    rw [he] at hb
    norm_num [physicalTranslation, strandSign] at hb
    linarith [hb.1, hb.2.1]
  · by_cases hmiddle : v ≤ 3 * width m + 15
    · have hr : v ∈ runInterval m 2 := by
        norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius]
        constructor <;> linarith [hv.1, hv.2, hf.2, hl.1]
      have hg : affineRunGate m 2 v := Or.inr (Or.inl ⟨by linarith, hmiddle⟩)
      rw [old23_raw_affine m 2 v hr hg]
      norm_num [runAffine]
    · let s := 4 * width m + 13 - v
      have hs : s ∈ Icc (lastCut m hm) (2 * (m : ℝ)) := by
        constructor <;> dsimp [s] <;> linarith [hv.2]
      have hs' : s ∈ Icc (0 : ℝ) (2 * (m : ℝ)) :=
        ⟨by linarith [hs.1, hl.1], hs.2⟩
      have he : traversalClock m (physicalBoxTraversal 0 1) s = v := by
        norm_num [traversalClock, physicalBoxTraversal, s] <;> ring
      have hc := lastSheet_cosine_bounds m hm s hs
      have heq := congrFun (rawProjected_traversal_eq_physicalSheetPoint m 0 1 s hs') 1
      rw [he] at heq
      norm_num [physicalSheetPoint, physicalTranslation, strandSign] at heq
      linarith [hc.2]

private theorem old23_three_y (q : DoubleTwistSeifertOuterPlanarCarrier.Plane)
    (hq : q ∈ outerOldImage m hm (3 : Fin 4)) : -2 < q 1 := by
  rw [outerOldImage_eq_clock_image] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  rw [outerOld_start_clock, outerOld_end_clock] at hv
  norm_num at hv
  have hf := firstCut_bounds m hm
  have hl := lastCut_bounds m hm
  have hW := width_ge_two m
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hwm : width m = 2 * (m : ℝ) + 2 := rfl
  have hP : period m = 8 * width m + 50 := rfl
  have ht : v ∈ Icc (0 : ℝ) (period m) := by
    constructor <;> linarith [hv.1, hv.2, hf.2, hl.1]
  rw [clockCurve_eq_raw_Icc m v ht]
  exact old23_raw_three_y m hm v ⟨by linarith [hv.1], by linarith [hv.2]⟩

private theorem old23_first_port_clock :
    portX m hm 2 0 = width m + 5 + firstWidthClock m hm zeroWidth := by
  have hy : capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth = 0 :=
    capY_zero (firstRadius m hm) (firstRadius_pos m hm)
  have hc : endClock m hm (firstCapIndex 1) 0 = firstWidthClock m hm zeroWidth := by
    change endClock m hm (firstCapIndex 1) 0 =
      OrientedCrossingSmoothing.actualInverse m (endRoot m hm (firstCapIndex 0))
        (OrientedCrossingSmoothing.capGap (firstRadius m hm) (firstRadius m hm / 2)
          (capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth))
    rw [endClock_formula, firstEndRadius_eq, hy]
    simp only [firstEndRoot_eq]
  have hc1 : endClock m hm 2 0 = firstWidthClock m hm zeroWidth := by
    simpa only [firstCapIndex, Matrix.cons_val_one, Matrix.cons_val_zero] using hc
  unfold endClock at hc1
  rw [endBox_eq_vector] at hc1
  norm_num [physicalTranslation] at hc1
  linarith

private theorem old23_port_x_gap : -2 < portX m hm 2 0 := by
  rw [old23_first_port_clock]
  have hb := widthClock_bounds m hm zeroWidth
  have hq := coarseLower_quarter m hm
  have hW := width_ge_two m
  linarith [hb.1]

private def old23_planeDistanceSq
    (q : DoubleTwistSeifertOuterPlanarCarrier.Plane) (t : unitInterval) : ℝ :=
  (portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 - q 0)^2 +
  (portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 1 - q 1)^2

private theorem old23_planeDistanceSq_pos
    (q : DoubleTwistSeifertOuterPlanarCarrier.Plane)
    (hq : q ∈ outerOldImage m hm (2 : Fin 4) ∪ outerOldImage m hm (3 : Fin 4))
    (t : unitInterval) : 0 < old23_planeDistanceSq m hm q t := by
  let F := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  change 0 < (F 0 - q 0)^2 + (F 1 - q 1)^2
  have hc := PortTwoCore.portTwoRemoved_physicalCore1_halfplane m hm t
  have hy : F 1 = -2 := hc.2.1
  have hx : -2 < F 0 := (old23_port_x_gap m hm).trans_le hc.1
  by_contra hn
  have hle := le_of_not_gt hn
  have h0sq : (F 0 - q 0)^2 = 0 := by nlinarith [sq_nonneg (F 1 - q 1)]
  have h1sq : (F 1 - q 1)^2 = 0 := by nlinarith [sq_nonneg (F 0 - q 0)]
  have h0 : F 0 = q 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)
  have h1 : F 1 = q 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)
  have hqy : q 1 = -2 := by linarith
  rcases hq with h2 | h3
  · have hqx := old23_two_axis m hm q h2 hqy
    linarith
  · have hqy' := old23_three_y m hm q h3
    linarith

private theorem old23_distance_min (a : Fin 4) (ha : a = 2 ∨ a = 3) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ u t : unitInterval,
      μ ≤ old23_planeDistanceSq m hm (oldArc m (globalCycleDart m hm a) (u : ℝ)) t := by
  let G := fun z : unitInterval × unitInterval =>
    old23_planeDistanceSq m hm (oldArc m (globalCycleDart m hm a) (z.1 : ℝ)) z.2
  have hp0 : Continuous (fun t : unitInterval => physicalCorePath m hm 1 t) :=
    (physicalCorePath m hm 1).continuous
  have hp : Continuous (fun t : unitInterval =>
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)) :=
    continuous_subtype_val.comp hp0
  have hpair : Continuous (fun t : unitInterval =>
      ((1 : ℝ), (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space))) :=
    (continuous_const : Continuous (fun _ : unitInterval => (1 : ℝ))).prodMk hp
  have hjoint : Continuous (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
      portTwoShearRemoval m hm q.1 q.2) := (OffDiagonalTenShear.removal_properties m hm).1
  have hcore : Continuous (fun t : unitInterval => portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)) := by
    have h0 := Continuous.comp'
      (f := fun t : unitInterval =>
        ((1 : ℝ), (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)))
      (g := fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
        portTwoShearRemoval m hm q.1 q.2) hjoint hpair
    exact h0.congr (fun _ => rfl)
  have hc (j : Fin 3) : Continuous (fun z : unitInterval × unitInterval =>
      portTwoShearRemoval m hm 1 (physicalCorePath m hm 1 z.2 : DoubleTwistSeifertPositiveBandSurface.Space) j) := by
    have h0 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => z.2)
      (g := fun t : unitInterval => portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space))
      hcore continuous_snd
    have hv : Continuous (fun z : unitInterval × unitInterval => portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 z.2 : DoubleTwistSeifertPositiveBandSurface.Space)) :=
      h0.congr (fun _ => rfl)
    have h1 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 z.2 : DoubleTwistSeifertPositiveBandSurface.Space))
      (g := fun v : DoubleTwistSeifertPositiveBandSurface.Space => v j)
      (continuous_apply j) hv
    exact h1.congr (fun _ => rfl)
  have ho (j : Fin 2) : Continuous (fun z : unitInterval × unitInterval =>
      oldArc m (globalCycleDart m hm a) (z.1 : ℝ) j) := by
    have h0 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => z.1)
      (g := fun u : unitInterval => (u : ℝ))
      continuous_subtype_val continuous_fst
    have hu : Continuous (fun z : unitInterval × unitInterval => (z.1 : ℝ)) :=
      h0.congr (fun _ => rfl)
    have h1 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => (z.1 : ℝ))
      (g := fun u : ℝ => oldArc m (globalCycleDart m hm a) u)
      (oldArc_smooth m (globalCycleDart m hm a)).continuous hu
    have hv : Continuous (fun z : unitInterval × unitInterval =>
        oldArc m (globalCycleDart m hm a) (z.1 : ℝ)) :=
      h1.congr (fun _ => rfl)
    have h2 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval =>
        oldArc m (globalCycleDart m hm a) (z.1 : ℝ))
      (g := fun q : DoubleTwistSeifertOuterPlanarCarrier.Plane => q j)
      (continuous_apply j) hv
    exact h2.congr (fun _ => rfl)
  have hG : Continuous G := by
    have hpoly := (((hc 0).sub (ho 0)).pow 2).add (((hc 1).sub (ho 1)).pow 2)
    exact hpoly.congr (fun _ => rfl)
  have hpos (z : unitInterval × unitInterval) : 0 < G z := by
    have hq : oldArc m (globalCycleDart m hm a) (z.1 : ℝ) ∈ outerOldImage m hm a :=
      ⟨(z.1 : ℝ), z.1.property, rfl⟩
    apply old23_planeDistanceSq_pos m hm _ _ z.2
    rcases ha with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr hq
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (unitInterval × unitInterval))).exists_isMinOn
      Set.univ_nonempty hG.continuousOn
  refine ⟨G z, hpos z, ?_⟩
  intro u t
  exact (isMinOn_iff.mp hmin) (u, t) (Set.mem_univ _)

private theorem old23_union_distance_min : ∃ μ : ℝ, 0 < μ ∧
    ∀ q ∈ outerOldImage m hm (2 : Fin 4) ∪ outerOldImage m hm (3 : Fin 4),
      ∀ t : unitInterval, μ ≤ old23_planeDistanceSq m hm q t := by
  obtain ⟨μ1, hμ1, hb1⟩ := old23_distance_min m hm 2 (Or.inl rfl)
  obtain ⟨μ2, hμ2, hb2⟩ := old23_distance_min m hm 3 (Or.inr rfl)
  refine ⟨min μ1 μ2, lt_min hμ1 hμ2, ?_⟩
  intro q hq t
  rcases hq with h1 | h2
  · obtain ⟨u, hu, he⟩ := h1
    have hb := hb1 ⟨u, hu⟩ t
    change μ1 ≤ old23_planeDistanceSq m hm (oldArc m (globalCycleDart m hm 2) u) t at hb
    rw [he] at hb
    exact le_trans (min_le_left _ _) hb
  · obtain ⟨u, hu, he⟩ := h2
    have hb := hb2 ⟨u, hu⟩ t
    change μ2 ≤ old23_planeDistanceSq m hm (oldArc m (globalCycleDart m hm 3) u) t at hb
    rw [he] at hb
    exact le_trans (min_le_right _ _) hb

private theorem old23_normal_planar_sq_le (w : PositiveCarrier m hm) :
    (positiveUnitNormal m hm w 0)^2 + (positiveUnitNormal m hm w 1)^2 ≤ 1 := by
  have hu : (positiveUnitNormal m hm w 0)^2 + (positiveUnitNormal m hm w 1)^2 +
      (positiveUnitNormal m hm w 2)^2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_succ, pow_two, add_assoc] using positiveUnitNormal_dotProduct_unit m hm w
  nlinarith [sq_nonneg (positiveUnitNormal m hm w 2)]

private theorem exists_old23_raw_avoid : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ ε ∈ Ioo 0 δ, ∀ w : PositiveCarrier m hm,
      (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) ∈
        outerOldImage m hm (2 : Fin 4) ∪ outerOldImage m hm (3 : Fin 4) →
      ∀ t : unitInterval,
        let D := r3ToE3 (portTwoShearRemoval m hm 1
            (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)) -
          r3ToE3 (rawNormalOffset m hm (-ε) w)
        D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨μ, hμ, hbound⟩ := old23_union_distance_min m hm
  refine ⟨min 1 μ, lt_min (by norm_num) hμ, min_le_left _ _, ?_⟩
  intro ε hε w hw t
  let F := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let N := positiveUnitNormal m hm w
  let D := r3ToE3 F - r3ToE3 (rawNormalOffset m hm (-ε) w)
  change D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1]
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεμ : ε < μ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hεsq : ε^2 < μ := by
    have hh : ε^2 < ε := by
      simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hε1 hε.1
    exact hh.trans hεμ
  have hplanar : ¬ (D 0 = 0 ∧ D 1 = 0) := by
    rintro ⟨h0, h1⟩
    change F 0 - ((w : DoubleTwistSeifertPositiveBandSurface.Space) 0 + (-ε) * N 0) = 0 at h0
    change F 1 - ((w : DoubleTwistSeifertPositiveBandSurface.Space) 1 + (-ε) * N 1) = 0 at h1
    have hc0 : F 0 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 0 = -ε * N 0 := by linarith
    have hc1 : F 1 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 1 = -ε * N 1 := by linarith
    have hg := hbound (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) hw t
    change μ ≤ (F 0 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 0)^2 +
      (F 1 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 1)^2 at hg
    rw [hc0, hc1] at hg
    have hn : (N 0)^2 + (N 1)^2 ≤ 1 := old23_normal_planar_sq_le m hm w
    have hs : (-ε * N 0)^2 + (-ε * N 1)^2 ≤ ε^2 := by
      calc
        _ = ε^2 * ((N 0)^2 + (N 1)^2) := by ring
        _ ≤ ε^2 * 1 := mul_le_mul_of_nonneg_left hn (sq_nonneg ε)
        _ = ε^2 := mul_one _
    linarith
  have hne : D ≠ 0 := by
    intro hz
    apply hplanar
    constructor <;> rw [hz] <;> rfl
  refine ⟨hne, ?_⟩
  intro he
  have hs : ‖D‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne)
  have h0 : ‖D‖⁻¹ * D 0 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 0) he
    simpa using hh
  have h1 : ‖D‖⁻¹ * D 1 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
    simpa using hh
  exact hplanar ⟨(mul_eq_zero.mp h0).resolve_left hs, (mul_eq_zero.mp h1).resolve_left hs⟩

/-- Actual noncap2 physical0 boundary points cannot give north against the open core1 clock. -/
theorem exists_physicalZero_noncapTwo_actualGauss_avoid : ∃ δ : ℝ, 0 < δ ∧
    ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      ∀ (s t : unitInterval), boundaryClock s → (t : ℝ) ∈ Ioo (1 / 2) (3 / 4) →
        (∀ y : ℝ, y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) →
          boundaryCoreLoop m hm 0 s ≠
            bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y))) →
        (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
          (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) ≠
            WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
  obtain ⟨δ, hδ, hδle, hOld⟩ := exists_old23_raw_avoid m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεle hεlt s t hs ht houtside
  have hεold : ε ∈ Ioo 0 δ := ⟨hε.1, hεlt⟩
  have hεone : ε ∈ Ioo 0 1 := ⟨hε.1, lt_of_lt_of_le hεlt hδle⟩
  let w := boundaryCoreLoop m hm 0 s
  let u : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩
  let ζ : TargetLinkingGaussMap.Torus := (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))
  let D : TargetLinkingGaussMap.E3 := r3ToE3 (portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)) -
    r3ToE3 (rawNormalOffset m hm (-ε) w)
  have havoid : D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1] := by
    have hc : coveredZero m hm w := boundaryCoreLoop_physicalZero_boundary_cover m hm s hs
    rcases hc with hold | ⟨a, ha, y, hy, hA⟩
    · exact hOld ε hεold w hold u
    · rcases ha with rfl | rfl | rfl
      · have hh := cap13_raw_avoid m hm 1 (Or.inl rfl) y hy ε hεone u
        rw [← hA] at hh
        exact hh
      · exact (houtside y hy hA).elim
      · have hh := cap13_raw_avoid m hm 3 (Or.inr rfl) y hy ε hεone u
        rw [← hA] at hh
        exact hh
  have hB : closedLoopMap (boundaryCoreLoop m hm 1) ((t : ℝ) : LoopCircle) =
      physicalCorePath m hm 1 u := by
    rw [closedLoopMap_apply, boundaryCoreLoop_coreClock m hm 1 t ht]
  have hAloop : closedLoopMap (boundaryCoreLoop m hm 0) ((s : ℝ) : LoopCircle) = w := by
    rw [closedLoopMap_apply]
  have hd : offDiagonalTenDifference m hm ε (1, ζ) = D := by
    change r3ToE3 (portTwoShearRemoval m hm 1
        (closedLoopMap (boundaryCoreLoop m hm 1) ((t : ℝ) : LoopCircle) :
          DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm 0) ((s : ℝ) : LoopCircle))) = D
    rw [hB, hAloop]
  have hGauss : (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ :
      TargetLinkingGaussMap.E3) = ‖D‖⁻¹ • D := by
    change ‖offDiagonalTenDifference m hm ε (1, ζ)‖⁻¹ • offDiagonalTenDifference m hm ε (1, ζ) = _
    rw [hd]
  change (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ :
    TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1]
  rw [hGauss]
  exact havoid.2

#check boundaryCoreLoop_physicalZero_boundary_cover
#check exists_physicalZero_noncapTwo_actualGauss_avoid
#print axioms boundaryCoreLoop_physicalZero_boundary_cover
#print axioms exists_physicalZero_noncapTwo_actualGauss_avoid
#print boundaryCoreLoop_physicalZero_boundary_cover
#print exists_physicalZero_noncapTwo_actualGauss_avoid
end KnotHolonomy.ProofExecution20261018.Task0302.PhysicalZeroBoundary
