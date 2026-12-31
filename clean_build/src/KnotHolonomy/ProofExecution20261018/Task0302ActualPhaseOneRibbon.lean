import KnotHolonomy.ProofExecution20261018.Task0302FiniteWidthPhaseHomotopy

/-!
# The actual phase-one end collars lie on the original graph ribbon

The clock and width here are the original endpoint-matched physical-width
extension.  Positive widths and fixed end collars are chosen internally.
The original trimming gates put the actual horizontal point between the
two actual slit edges, strictly between them away from the endpoints.

The graph representation retains the original height profile.  It therefore
also applies after multiplying that height by any nonnegative parameter and
uses the already proved whole inverse-Bowl intersection theorem.  No global
projection injectivity, smooth annulus, or framing value is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology Matrix

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualPhaseOneRibbon

open KnotHolonomy.Geometry KnotHolonomy.Family
open OrientedCrossingSmoothing SeifertPositiveSurfaceSpine
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertBandLocalGeometry SmoothTwistBox DoubleTwistCrossingIndex
open DoubleTwistSeifertPermutation
open DoubleTwistLayout
open DoubleTwistSeifertGlobalPortSources (portGraph)
open ActualFoldStraightening ActualBandParallelStrip ActualBandTransverseFrame
open BowlSlitBinding ReferenceGraphRibbon ActualPhaseWinding CollaredPhaseHomotopy
open FiniteWidthPhaseHomotopy

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The literal physical y displacement of the inverse actual band. -/
def ribbonAmplitude (t : unitInterval) (y : ℝ) : ℝ :=
  (expandedWidth m hm t y : ℝ) *
    Real.cos (fullPhase m (expandedClock m hm t y))

/-- The actual x coordinate expressed in the original slit interval. -/
def ribbonParameter (t : unitInterval) (y : ℝ) : ℝ :=
  (physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y -
      lLeft m hm (ribbonAmplitude m hm t y - 2)) /
    (lRight m hm (ribbonAmplitude m hm t y - 2) -
      lLeft m hm (ribbonAmplitude m hm t y - 2))

/-- The actual inverse-band horizontal coordinates with its original height
multiplied by `κ`.  In a phase-one collar this is the complete actual point. -/
def heightPoint (κ : ℝ) (t : unitInterval) (y : ℝ) : R3 :=
  ![physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y,
    -2 + ribbonAmplitude m hm t y,
    κ * positiveHeight m hm (expandedClock m hm t y)]

theorem inverseBandCurve_eq_heightPoint (t : unitInterval) (y : ℝ)
    (hβ : splitBeta m hm (expandedClock m hm t y) = 0) :
    inverseBandCurve m hm t y = heightPoint m hm 1 t y := by
  rw [inverseBandCurve_formula]
  ext i
  fin_cases i <;> simp [heightPoint, ribbonAmplitude, hβ]
  rfl

private theorem expandedWidth_pos (t : unitInterval) (y : ℝ) (hy : 0 < y) :
    0 < (expandedWidth m hm t y : ℝ) := by
  have hF : 0 < capRatio
      (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 0)) y :=
    div_pos hy (capGap_pos _ _ (half_pos (endRadius_pos m hm _)) _)
  have hL : 0 < capRatio
      (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 1)) y :=
    div_pos hy (capGap_pos _ _ (half_pos (endRadius_pos m hm _)) _)
  change 0 < (1 - (t : ℝ)) * capRatio
    (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 0)) y +
      (t : ℝ) * capRatio
        (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 1)) y
  by_cases ht : (t : ℝ) = 1
  · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hL
  · have h0 : 0 < 1 - (t : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
    exact add_pos_of_pos_of_nonneg (mul_pos h0 hF) (mul_nonneg t.property.1 hL.le)

private theorem exists_expandedWidth_small :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : unitInterval) (y : ℝ), |y| < δ →
      (expandedWidth m hm t y : ℝ) < collarHalfWidth m hm := by
  let U : Set ℝ := {y |
    capRatio (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 0)) y <
        collarHalfWidth m hm ∧
      capRatio (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 1)) y <
        collarHalfWidth m hm}
  have hU : IsOpen U :=
    (isOpen_lt (capRatio_continuous _ (endRadius_pos m hm _)) continuous_const).inter
      (isOpen_lt (capRatio_continuous _ (endRadius_pos m hm _)) continuous_const)
  have h0 : (0 : ℝ) ∈ U := by
    change capRatio _ 0 < _ ∧ capRatio _ 0 < _
    simpa only [capRatio_zero] using
      And.intro (collarHalfWidth_pos m hm) (collarHalfWidth_pos m hm)
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨δ, hδ, ?_⟩
  intro t y hy
  have hcap := hB (show y ∈ Metric.ball 0 δ from by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy)
  change (1 - (t : ℝ)) * capRatio
    (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 0)) y +
      (t : ℝ) * capRatio
        (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 1)) y < _
  by_cases ht : (t : ℝ) = 1
  · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hcap.2
  · have h0t : 0 < 1 - (t : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
    have hF := mul_lt_mul_of_pos_left hcap.1 h0t
    have hL := mul_le_mul_of_nonneg_left hcap.2.le t.property.1
    nlinarith

private theorem exists_actual_clock_collar :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : unitInterval) (y : ℝ), |y| < δ →
      ((t : ℝ) ≤ δ → expandedClock m hm t y < firstClock m hm) ∧
      (1 - δ ≤ (t : ℝ) → lastClock m hm < expandedClock m hm t y) := by
  let U0 : Set (unitInterval × ℝ) :=
    {q | expandedClock m hm q.1 q.2 < firstClock m hm}
  let U1 : Set (unitInterval × ℝ) :=
    {q | lastClock m hm < expandedClock m hm q.1 q.2}
  have hU0 : IsOpen U0 := isOpen_lt (expandedClock_joint_continuous m hm) continuous_const
  have hU1 : IsOpen U1 := isOpen_lt continuous_const (expandedClock_joint_continuous m hm)
  have h0 : ((0 : unitInterval), (0 : ℝ)) ∈ U0 := by
    change expandedClock m hm 0 0 < firstClock m hm
    rw [expandedClock_zero]
    change firstWidthClock m hm zeroWidth +
      (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * 0 < _
    simpa only [mul_zero, add_zero] using (widthClock_bounds m hm zeroWidth).2.1
  have h1 : ((1 : unitInterval), (0 : ℝ)) ∈ U1 := by
    change lastClock m hm < expandedClock m hm 1 0
    rw [expandedClock_zero]
    change _ < firstWidthClock m hm zeroWidth +
      (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * 1
    simpa only [mul_one, add_sub_cancel] using (widthClock_bounds m hm zeroWidth).2.2.2.1
  obtain ⟨d0, hd0, hB0⟩ := Metric.isOpen_iff.mp hU0 (0, 0) h0
  obtain ⟨d1, hd1, hB1⟩ := Metric.isOpen_iff.mp hU1 (1, 0) h1
  let δ : ℝ := min d0 d1 / 2
  have hδ : 0 < δ := half_pos (lt_min hd0 hd1)
  have hδ0 : δ < d0 := by dsimp only [δ]; linarith [min_le_left d0 d1]
  have hδ1 : δ < d1 := by dsimp only [δ]; linarith [min_le_right d0 d1]
  refine ⟨δ, hδ, ?_⟩
  intro t y hy
  constructor
  · intro ht
    change (t, y) ∈ U0
    apply hB0
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · change dist (t : ℝ) 0 < d0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact ht.trans_lt hδ0
    · change dist y 0 < d0
      simpa only [Real.dist_eq, sub_zero] using hy.trans hδ0
  · intro ht
    change (t, y) ∈ U1
    apply hB1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · change dist (t : ℝ) 1 < d1
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
      linarith
    · change dist y 0 < d1
      simpa only [Real.dist_eq, sub_zero] using hy.trans hδ1

private theorem actual_source_not_axis (t : unitInterval) (y : ℝ)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    finalBand m hm (Fin.rev (0 : Fin 2))
      (bandRectanglePoint m hm (t, expandedWidth m hm t y)) ∉ attachingAxes m hm := by
  intro haxis
  obtain ⟨a, v, hv, he⟩ := Set.mem_iUnion.mp haxis
  have hb : (bandSquare m hm (Fin.rev (0 : Fin 2))
      (t, expandedWidth m hm t y)).val ∈ negativeBowlSet m hm := by
    change finalBand m hm (Fin.rev (0 : Fin 2))
      (bandRectanglePoint m hm (t, expandedWidth m hm t y)) ∈ _
    rw [← he]
    exact portGraph_mem_bowl m hm a v (abs_le.mpr hv)
  rcases (bandSquare_mem_bowl_iff m hm (Fin.rev (0 : Fin 2))
    (t, expandedWidth m hm t y)).mp hb with h0 | h1
  · have hh : (t : ℝ) = 0 := congrArg Subtype.val h0
    linarith
  · have hh : (t : ℝ) = 1 := congrArg Subtype.val h1
    linarith

private theorem actual_horizontal_bounds (t : unitInterval) (y : ℝ)
    (hA : |ribbonAmplitude m hm t y| ≤ collarHalfWidth m hm)
    (hc : 0 < Real.cos (fullPhase m (expandedClock m hm t y)))
    (hside : expandedClock m hm t y < firstClock m hm ∨
      lastClock m hm < expandedClock m hm t y) :
    (lLeft m hm (ribbonAmplitude m hm t y - 2) ≤
        physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y ∧
      physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y ≤
        lRight m hm (ribbonAmplitude m hm t y - 2)) ∧
    (0 < (t : ℝ) → (t : ℝ) < 1 →
      lLeft m hm (ribbonAmplitude m hm t y - 2) <
          physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y ∧
        physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y <
          lRight m hm (ribbonAmplitude m hm t y - 2)) := by
  let r := expandedClock m hm t y
  let A := ribbonAmplitude m hm t y
  let x := bandRectanglePoint m hm (t, expandedWidth m hm t y)
  have hx := bandRectanglePoint_mem m hm (t, expandedWidth m hm t y)
  have hx0 : x 0 = r := bandRectanglePoint_clock m hm (t, expandedWidth m hm t y)
  have hx1 : x 1 = (expandedWidth m hm t y : ℝ) :=
    bandRectanglePoint_width m hm (t, expandedWidth m hm t y)
  have hY : physicalY m x = A := by
    change x 1 * cosineCoordinate m (x 0) = A
    rw [hx0, hx1]
    rfl
  have hquarter := trimmed_clock_quarter_bounds m hm x hx
  rw [hx0] at hquarter
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA1 : |A| ≤ 1 := by
    exact hA.trans ((collarHalfWidth_le_sixteenth m hm).trans (by norm_num))
  have hGF0 := gap_closed_bounds (firstR m hm) (firstRadius_pos m hm)
    (targetRadius_le m (zeroHalf m hm)) A hA1
  have hGL0 := gap_closed_bounds (lastR m hm) (lastRadius_pos m hm)
    (targetRadius_le m (lastHalf m hm)) A hA1
  have hGF : gap (firstR m hm) A ∈ Icc (0 : ℝ) 1 := ⟨hGF0.1.le, hGF0.2⟩
  have hGL : gap (lastR m hm) A ∈ Icc (0 : ℝ) 1 := ⟨hGL0.1.le, hGL0.2⟩
  have hC : Real.cos (fullPhase m r) ∈ Icc (0 : ℝ) 1 :=
    ⟨hc.le, Real.cos_le_one _⟩
  have hLeft : lLeft m hm (A - 2) = width m + 5 + firstInverse (gap (firstR m hm) A) := by
    simp only [lLeft, sub_add_cancel]
  have hRight : lRight m hm (A - 2) =
      width m + 5 + lastInverse m (gap (lastR m hm) A) := by
    simp only [lRight, sub_add_cancel]
  change (lLeft m hm (A - 2) ≤ width m + 5 + r ∧
      width m + 5 + r ≤ lRight m hm (A - 2)) ∧
    (0 < (t : ℝ) → (t : ℝ) < 1 →
      lLeft m hm (A - 2) < width m + 5 + r ∧
        width m + 5 + r < lRight m hm (A - 2))
  rw [hLeft, hRight]
  rcases hside with hfirst | hlast
  · have hr : r < 1 / 2 := by simpa only [firstClock_eq] using hfirst
    have hrI : r ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hquarter.1], hr.le⟩
    have hInv : firstInverse (Real.cos (fullPhase m r)) = r := by
      change firstInverse (cosineCoordinate m r) = r
      rw [cosine_firstCell m hm r ⟨hrI.1, by linarith [hrI.2]⟩]
      exact firstInverse_halfCos r hrI
    have hgate : Real.cos (fullPhase m r) ≤ gap (firstR m hm) A := by
      rcases hx.1.2 with hbefore | hgate
      · change firstClock m hm ≤ x 0 at hbefore
        have hn : firstClock m hm ≤ r := by simpa only [hx0] using hbefore
        exact False.elim (not_le_of_gt hfirst hn)
      · have hh : cosineCoordinate m (x 0) ≤
            capGap (firstRadius m hm) (firstRadius m hm / 2) (physicalY m x) := hgate.2
        simpa only [hx0, hY, cosineCoordinate, gap, firstR, firstRadius] using hh
    have hleft := firstInverse_strictAntiOn.antitoneOn hC hGF hgate
    rw [hInv] at hleft
    have hright : r < lastInverse m (gap (lastR m hm) A) := by
      linarith [(lastInverse_bounds m (gap (lastR m hm) A)).1]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro ht0 ht1
    have hnot := actual_source_not_axis m hm t y ht0 ht1
    have hopen := firstGate_open_alternative m hm (Fin.rev (0 : Fin 2)) x hx hnot
    have hstrict : Real.cos (fullPhase m r) < gap (firstR m hm) A := by
      rcases hopen with hbefore | hgate
      · have hn : firstClock m hm < r := by simpa only [hx0] using hbefore
        exact False.elim (lt_asymm hfirst hn)
      · simpa only [hx0, hY, cosineCoordinate, gap, firstR, firstRadius] using hgate.2
    have hleft' := firstInverse_strictAntiOn hC hGF hstrict
    rw [hInv] at hleft'
    exact ⟨by linarith, by linarith⟩
  · have hr : 2 * (m : ℝ) - 1 / 2 < r := by simpa only [lastClock_eq] using hlast
    have hrI : 2 * (m : ℝ) - r ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [hquarter.2], by linarith⟩
    have hInv : lastInverse m (Real.cos (fullPhase m r)) = r := by
      change lastInverse m (cosineCoordinate m r) = r
      rw [cosine_lastCell m hm r ⟨by linarith [hrI.2], by linarith [hrI.1]⟩,
        lastInverse, firstInverse_halfCos _ hrI]
      ring
    have hgate : Real.cos (fullPhase m r) ≤ gap (lastR m hm) A := by
      rcases hx.2 with hbefore | hgate
      · change x 0 ≤ lastClock m hm at hbefore
        have hn : r ≤ lastClock m hm := by simpa only [hx0] using hbefore
        exact False.elim (not_le_of_gt hlast hn)
      · have hh : cosineCoordinate m (x 0) ≤
            capGap (lastRadius m hm) (lastRadius m hm / 2) (physicalY m x) := hgate.2
        simpa only [hx0, hY, cosineCoordinate, gap, lastR, lastRadius] using hh
    have hright := (lastInverse_strictMonoOn m).monotoneOn hC hGL hgate
    rw [hInv] at hright
    have hleft : firstInverse (gap (firstR m hm) A) < r := by
      linarith [(firstInverse_bounds (gap (firstR m hm) A)).2]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro ht0 ht1
    have hnot := actual_source_not_axis m hm t y ht0 ht1
    have hopen := lastGate_open_alternative m hm (Fin.rev (0 : Fin 2)) x hx hnot
    have hstrict : Real.cos (fullPhase m r) < gap (lastR m hm) A := by
      rcases hopen with hbefore | hgate
      · have hn : r < lastClock m hm := by simpa only [hx0] using hbefore
        exact False.elim (lt_asymm hlast hn)
      · simpa only [hx0, hY, cosineCoordinate, gap, lastR, lastRadius] using hgate.2
    have hright' := lastInverse_strictMonoOn m hC hGL hstrict
    rw [hInv] at hright'
    exact ⟨by linarith, by linarith⟩

/-- Exact algebraic graph representation, with the original height retained.
The interval membership of the parameter is proved separately from the
original trimming gates. -/
theorem heightPoint_eq_graphRibbon (κ : ℝ) (t : unitInterval) (y : ℝ)
    (hA : |ribbonAmplitude m hm t y| ≤ collarHalfWidth m hm) :
    heightPoint m hm κ t y =
      graphRibbon m hm κ (ribbonParameter m hm t y, ribbonAmplitude m hm t y) := by
  let A := ribbonAmplitude m hm t y
  let s := ribbonParameter m hm t y
  let r := expandedClock m hm t y
  have hd := l_width_pos m hm (A - 2)
  have hs : s * (lRight m hm (A - 2) - lLeft m hm (A - 2)) =
      physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + r - lLeft m hm (A - 2) :=
    div_mul_cancel₀ _ hd.ne'
  have hx : (1 - s) * lLeft m hm (A - 2) + s * lRight m hm (A - 2) =
      physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + r := by nlinarith [hs]
  have hformula := originalZeroSlitStrip_formula m hm s A
    (hA.trans (collarHalfWidth_le_slit m hm))
  have hclock : graphClock m hm (s, A) = r := by
    unfold graphClock
    rw [hformula]
    change (1 - s) * lLeft m hm (A - 2) + s * lRight m hm (A - 2) -
      physicalTranslation m (Fin.rev (0 : Fin 2)) 0 = r
    rw [hx]
    ring
  change heightPoint m hm κ t y = graphRibbon m hm κ (s, A)
  ext i
  fin_cases i
  · change physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + r =
      originalZeroSlitStrip m hm (s, A) 0
    rw [hformula]
    exact hx.symm
  · change -2 + A = originalZeroSlitStrip m hm (s, A) 1
    rw [hformula]
    change -2 + A = A - 2
    ring
  · change κ * positiveHeight m hm r = κ * positiveHeight m hm (graphClock m hm (s, A))
    rw [hclock]

theorem inverseBandCurve_eq_graphRibbon (t : unitInterval) (y : ℝ)
    (hA : |ribbonAmplitude m hm t y| ≤ collarHalfWidth m hm)
    (hβ : splitBeta m hm (expandedClock m hm t y) = 0) :
    inverseBandCurve m hm t y =
      graphRibbon m hm 1 (ribbonParameter m hm t y, ribbonAmplitude m hm t y) :=
  (inverseBandCurve_eq_heightPoint m hm t y hβ).trans
    (heightPoint_eq_graphRibbon m hm 1 t y hA)

/-- The physical displacement at either actual cap is exactly the original y. -/
theorem ribbonAmplitude_end (e : Fin 2) (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    ribbonAmplitude m hm (endpointClock e) y = y := by
  have h := congrArg (fun p : R3 => p 1) (inverseBandCurve_endpoint_eq_slit m hm e y hy)
  rw [inverseBandCurve_formula, originalZeroSlitStrip_formula m hm _ y
    (hy.trans (collarHalfWidth_le_slit m hm))] at h
  change -2 + ribbonAmplitude m hm (endpointClock e) y = y - 2 at h
  linarith

/-- Both endpoints use the exact original normalized slit endpoints. -/
theorem ribbonParameter_end (e : Fin 2) (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    ribbonParameter m hm (endpointClock e) y = (endpointClock e : ℝ) := by
  have h := congrArg (fun p : R3 => p 0) (inverseBandCurve_endpoint_eq_slit m hm e y hy)
  rw [inverseBandCurve_formula, originalZeroSlitStrip_formula m hm _ y
    (hy.trans (collarHalfWidth_le_slit m hm))] at h
  change physicalTranslation m (Fin.rev (0 : Fin 2)) 0 +
      expandedClock m hm (endpointClock e) y =
    (1 - (endpointClock e : ℝ)) * lLeft m hm (y - 2) +
      (endpointClock e : ℝ) * lRight m hm (y - 2) at h
  unfold ribbonParameter
  rw [ribbonAmplitude_end m hm e y hy, h]
  fin_cases e
  · change ((1 - 0) * lLeft m hm (y - 2) + 0 * lRight m hm (y - 2) -
      lLeft m hm (y - 2)) / (lRight m hm (y - 2) - lLeft m hm (y - 2)) = 0
    simp
  · change ((1 - 1) * lLeft m hm (y - 2) + 1 * lRight m hm (y - 2) -
      lLeft m hm (y - 2)) / (lRight m hm (y - 2) - lLeft m hm (y - 2)) = 1
    simp only [sub_self, zero_mul, one_mul, zero_add]
    exact div_self (l_width_pos m hm (y - 2)).ne'

private theorem ribbonParameter_bounds (t : unitInterval) (y : ℝ)
    (hA : |ribbonAmplitude m hm t y| ≤ collarHalfWidth m hm)
    (hc : 0 < Real.cos (fullPhase m (expandedClock m hm t y)))
    (hside : expandedClock m hm t y < firstClock m hm ∨
      lastClock m hm < expandedClock m hm t y) :
    ribbonParameter m hm t y ∈ Icc (0 : ℝ) 1 ∧
      (0 < (t : ℝ) → (t : ℝ) < 1 → ribbonParameter m hm t y ∈ Ioo (0 : ℝ) 1) := by
  have hb := actual_horizontal_bounds m hm t y hA hc hside
  have hd := l_width_pos m hm (ribbonAmplitude m hm t y - 2)
  constructor
  · constructor
    · exact div_nonneg (sub_nonneg.mpr hb.1.1) hd.le
    · apply (div_le_iff₀ hd).mpr
      simpa only [one_mul] using sub_le_sub_right hb.1.2
        (lLeft m hm (ribbonAmplitude m hm t y - 2))
  · intro ht0 ht1
    have hs := hb.2 ht0 ht1
    constructor
    · exact div_pos (sub_pos.mpr hs.1) hd
    · apply (div_lt_iff₀ hd).mpr
      simpa only [one_mul] using sub_lt_sub_right hs.2
        (lLeft m hm (ribbonAmplitude m hm t y - 2))

private theorem ribbonParameter_edge_iff (t : unitInterval) (y : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm)
    (hs : 0 < (t : ℝ) → (t : ℝ) < 1 →
      ribbonParameter m hm t y ∈ Ioo (0 : ℝ) 1) :
    (ribbonParameter m hm t y = 0 ∨ ribbonParameter m hm t y = 1) ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hedge
    by_contra hn
    have ht0 : 0 < (t : ℝ) := by
      by_contra h0
      have he : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt h0) t.property.1)
      exact hn (Or.inl he)
    have ht1 : (t : ℝ) < 1 := by
      by_contra h1
      have he : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt h1))
      exact hn (Or.inr he)
    have hstrict := hs ht0 ht1
    rcases hedge with he | he <;> linarith [hstrict.1, hstrict.2]
  · rintro (rfl | rfl)
    · exact Or.inl (ribbonParameter_end m hm 0 y hy)
    · exact Or.inr (ribbonParameter_end m hm 1 y hy)

/-- Arbitrarily small positive physical widths and fixed actual end collars
have the exact graph representation.  All scalar bounds, strict interior
membership, and the whole inverse-Bowl exclusion are supplied internally.
The chosen bounds also lie inside the SINGLE fixed finite-width phase
homotopy already constructed in `FiniteWidthPhaseHomotopy`. -/
theorem exists_actual_phase_one_ribbon_below (aBound ηBound : ℝ)
    (haBound : 0 < aBound) (hηBound : 0 < ηBound) :
    ∃ a : ℝ, 0 < a ∧ a < aBound ∧ a < finiteCollarWidth m hm ∧
      ∃ η : ℝ, 0 < η ∧ η < ηBound ∧ η < finiteWidthBound m hm ∧
        η < collarHalfWidth m hm ∧ ∀ (t : unitInterval) (y : ℝ),
          0 < y → y < η → ((t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) →
            splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm t y)) ∧
            splitBeta m hm (expandedClock m hm t y) = 0 ∧
            0 < ribbonAmplitude m hm t y ∧
            ribbonAmplitude m hm t y < collarHalfWidth m hm ∧
            ribbonParameter m hm t y ∈ Icc (0 : ℝ) 1 ∧
            (0 < (t : ℝ) → (t : ℝ) < 1 →
              ribbonParameter m hm t y ∈ Ioo (0 : ℝ) 1) ∧
            inverseBandCurve m hm t y =
              graphRibbon m hm 1 (ribbonParameter m hm t y, ribbonAmplitude m hm t y) ∧
            (∀ κ : ℝ, heightPoint m hm κ t y =
              graphRibbon m hm κ (ribbonParameter m hm t y, ribbonAmplitude m hm t y)) ∧
            (∀ κ τ : ℝ, 0 ≤ κ →
              (heightPoint m hm κ t y ∈
                (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ↔
                t = 0 ∨ t = 1)) := by
  obtain ⟨dW, hdW, hwidth⟩ := exists_expandedWidth_small m hm
  obtain ⟨dC, hdC, hclock⟩ := exists_actual_clock_collar m hm
  let a : ℝ := min (min aBound (finiteCollarWidth m hm)) dC / 2
  have ha : 0 < a := half_pos (lt_min (lt_min haBound (finiteCollarWidth_pos m hm)) hdC)
  have haB : a < aBound := by
    have hb := (min_le_left (min aBound (finiteCollarWidth m hm)) dC).trans
      (min_le_left aBound (finiteCollarWidth m hm))
    dsimp only [a]
    linarith
  have haF : a < finiteCollarWidth m hm := by
    have hb := (min_le_left (min aBound (finiteCollarWidth m hm)) dC).trans
      (min_le_right aBound (finiteCollarWidth m hm))
    dsimp only [a]
    linarith [finiteCollarWidth_pos m hm]
  have haC : a < dC := by
    dsimp only [a]
    linarith [min_le_right (min aBound (finiteCollarWidth m hm)) dC]
  let η : ℝ := min (min ηBound (finiteWidthBound m hm))
    (min (collarHalfWidth m hm) (min dW dC)) / 2
  have hη : 0 < η := half_pos (lt_min (lt_min hηBound (finiteWidthBound_pos m hm))
    (lt_min (collarHalfWidth_pos m hm) (lt_min hdW hdC)))
  have hηB : η < ηBound := by
    have hb := (min_le_left (min ηBound (finiteWidthBound m hm))
      (min (collarHalfWidth m hm) (min dW dC))).trans
        (min_le_left ηBound (finiteWidthBound m hm))
    dsimp only [η]
    linarith
  have hηF : η < finiteWidthBound m hm := by
    have hb := (min_le_left (min ηBound (finiteWidthBound m hm))
      (min (collarHalfWidth m hm) (min dW dC))).trans
        (min_le_right ηBound (finiteWidthBound m hm))
    dsimp only [η]
    linarith [finiteWidthBound_pos m hm]
  have hηC : η < collarHalfWidth m hm := by
    have hb := (min_le_right (min ηBound (finiteWidthBound m hm))
      (min (collarHalfWidth m hm) (min dW dC))).trans (min_le_left _ _)
    dsimp only [η]
    linarith [collarHalfWidth_pos m hm]
  have hηW : η < dW := by
    have hb := ((min_le_right (min ηBound (finiteWidthBound m hm))
      (min (collarHalfWidth m hm) (min dW dC))).trans (min_le_right _ _)).trans
        (min_le_left dW dC)
    dsimp only [η]
    linarith
  have hηclock : η < dC := by
    have hb := ((min_le_right (min ηBound (finiteWidthBound m hm))
      (min (collarHalfWidth m hm) (min dW dC))).trans (min_le_right _ _)).trans
        (min_le_right dW dC)
    dsimp only [η]
    linarith
  refine ⟨a, ha, haB, haF, η, hη, hηB, hηF, hηC, ?_⟩
  intro t y hy0 hyη ht
  have hyabs : |y| = y := abs_of_pos hy0
  have hphase := actual_finite_collar_margin m hm t y
    (ht.elim (fun h => Or.inl (h.trans haF.le))
      (fun h => Or.inr (by linarith)))
    (by rw [hyabs]; exact hyη.trans hηF)
  have hc : 0 < Real.cos (fullPhase m (expandedClock m hm t y)) :=
    (splitThreshold_pos m hm).trans hphase
  have hβ := (relativePhase_eq_one_of_threshold_lt m hm _ hphase).1
  have hu0 := expandedWidth_pos m hm t y hy0
  have huW := hwidth t y (by rw [hyabs]; exact hyη.trans hηW)
  have hA0 : 0 < ribbonAmplitude m hm t y := mul_pos hu0 hc
  have hAW : ribbonAmplitude m hm t y < collarHalfWidth m hm :=
    (mul_le_of_le_one_right hu0.le (Real.cos_le_one _)).trans_lt huW
  have hA : |ribbonAmplitude m hm t y| ≤ collarHalfWidth m hm := by
    rw [abs_of_pos hA0]
    exact hAW.le
  have hclk := hclock t y (by rw [hyabs]; exact hyη.trans hηclock)
  have hside : expandedClock m hm t y < firstClock m hm ∨
      lastClock m hm < expandedClock m hm t y := by
    rcases ht with ht | ht
    · exact Or.inl (hclk.1 (ht.trans haC.le))
    · exact Or.inr (hclk.2 (by linarith))
  have hs := ribbonParameter_bounds m hm t y hA hc hside
  have hysmall : |y| ≤ collarHalfWidth m hm := by
    rw [hyabs]
    exact (hyη.trans hηC).le
  refine ⟨hphase, hβ, hA0, hAW, hs.1, hs.2,
    inverseBandCurve_eq_graphRibbon m hm t y hA hβ,
    fun κ => heightPoint_eq_graphRibbon m hm κ t y hA, ?_⟩
  intro κ τ hκ
  rw [heightPoint_eq_graphRibbon m hm κ t y hA,
    graphRibbon_mem_inverseBowl_iff m hm κ τ _ _ hκ hs.1 hA]
  exact ribbonParameter_edge_iff m hm t y hysmall hs.2

end KnotHolonomy.ProofExecution20261018.Task0302.ActualPhaseOneRibbon
