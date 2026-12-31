import KnotHolonomy.ProofExecution20261018.Task0302CapTwoYRoot

/-! Actual horizontal cap2/core localization and the ordered positive-height difference.
All conclusions are conditional on the two original horizontal coordinate equalities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoHorizontal
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

private theorem endClock_two_deriv_zero : deriv (endClock m hm 2) 0 = 0 := by
  have he : (fun y : ℝ => endClock m hm 2 (-y)) = endClock m hm 2 := by
    funext y
    rw [endClock_formula, endClock_formula, capGap_even]
  have hd : deriv (endClock m hm 2) 0 = -deriv (endClock m hm 2) 0 := by
    calc
      _ = deriv (fun y : ℝ => endClock m hm 2 (-y)) 0 := by rw [he]
      _ = _ := by simpa only [neg_zero] using deriv_comp_neg (endClock m hm 2) (0 : ℝ)
  linarith

private theorem cap_two_raw_at_zero (ε : ℝ) :
    KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 0))) =
      ![portX m hm 2 0 + ε, -2, 0] := by
  have h0 : (0 : ℝ) ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) := by
    constructor <;> linarith [endRadius_pos m hm (2 : Fin 4)]
  have hc := PortTwoCoordinates.capTwo_rawNormalOffset_coordinates m hm ε 0 h0
  simpa [endClock_two_deriv_zero] using hc

/-- The threshold and genuine original active2 membership are both produced internally. -/
theorem exists_capTwo_horizontal_localization : ∃ δ : ℝ, 0 < δ ∧
    ∀ ε ∈ Ioo 0 δ, ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
    ∀ t : unitInterval,
      let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)))
      let c := portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
      p 0 = c 0 → p 1 = c 1 → y = 0 ∧
        familyRibbon m hm 1 (positiveHeight m hm)
          (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 2 := by
  obtain ⟨δY, hδY, hY⟩ := CapTwoYRoot.exists_capTwo_raw_y_eq_neg_two_iff m hm
  obtain ⟨η, hη, hgap⟩ := PortTwoCore.exists_portTwo_active_x_gap m hm
  refine ⟨min δY η, lt_min hδY hη, ?_⟩
  intro ε hε y hy t
  let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
    (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)))
  let c := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  change p 0 = c 0 → p 1 = c 1 → y = 0 ∧
    familyRibbon m hm 1 (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 2
  intro h0 h1
  have hεY : ε ∈ Ioo 0 δY := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hc1 : c 1 = -2 := (PortTwoCore.portTwoRemoved_physicalCore1_halfplane m hm t).2.1
  have hy0 : y = 0 := (hY ε hεY y hy).mp (h1.trans hc1)
  have hp : p = ![portX m hm 2 0 + ε, -2, 0] := by
    change KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y))) = _
    rw [hy0]
    exact cap_two_raw_at_zero m hm ε
  have hcx : c 0 = portX m hm 2 0 + ε := by
    have hx := h0.symm
    rw [hp] at hx
    exact hx
  refine ⟨hy0, ?_⟩
  apply hgap t
  change c 0 < portX m hm 2 0 + η
  have hεη : ε < η := lt_of_lt_of_le hε.2 (min_le_right _ _)
  linarith

/-- Actual horizontal equalities imply the original ordered positive vertical difference.
This classifies such a pair conditionally and does not assert a hit exists or is unique. -/
theorem exists_capTwo_horizontal_coordinates : ∃ δ : ℝ, 0 < δ ∧
    ∀ ε ∈ Ioo 0 δ, ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
    ∀ t : unitInterval,
      let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)))
      let c := portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
      let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
      let q := bandPortCoordinates m hm 2 1 x
      let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
        (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
        (Real.smoothTransition (2 * (1 : ℝ))) q
      p 0 = c 0 → p 1 = c 1 → y = 0 ∧
        familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm 2 ∧
        q 0 = 0 ∧ q 2 = 0 ∧ q 1 < 0 ∧ θ ∈ Ioo (-Real.pi / 2) 0 ∧
        0 < Real.cos θ ∧ ε = -Real.cos θ * q 1 ∧
        c - p = ![0, 0, Real.sin θ * q 1] ∧ 0 < (c - p) 2 := by
  obtain ⟨δ1, hδ1, hloc⟩ := exists_capTwo_horizontal_localization m hm
  have hρ := rootRadius_pos m hm
  refine ⟨min δ1 (rootRadius m hm / 4), lt_min hδ1 (by positivity), ?_⟩
  intro ε hε y hy t
  let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
    (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)))
  let c := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let q := bandPortCoordinates m hm 2 1 x
  let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * (1 : ℝ))) q
  change p 0 = c 0 → p 1 = c 1 → y = 0 ∧
    familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm 2 ∧
    q 0 = 0 ∧ q 2 = 0 ∧ q 1 < 0 ∧ θ ∈ Ioo (-Real.pi / 2) 0 ∧
    0 < Real.cos θ ∧ ε = -Real.cos θ * q 1 ∧
    c - p = ![0, 0, Real.sin θ * q 1] ∧ 0 < (c - p) 2
  intro h0 h1
  have hεloc : ε ∈ Ioo 0 δ1 := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hερ : ε < rootRadius m hm / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  obtain ⟨hy0, hactive⟩ := hloc ε hεloc y hy t h0 h1
  have hcoords := PortTwoCoordinates.portTwoRemoved_physicalCore1_active_coordinates m hm t hactive
  change q 0 = 0 ∧ q 2 = 0 ∧ q 1 ≤ 0 ∧ θ ∈ Icc (-Real.pi / 2) 0 ∧
    c = ![portX m hm 2 0 - Real.cos θ * q 1, -2, Real.sin θ * q 1] at hcoords
  rcases hcoords with ⟨hq0, hq2, hq1, hθ, hc⟩
  have hp : p = ![portX m hm 2 0 + ε, -2, 0] := by
    change KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y))) = _
    rw [hy0]
    exact cap_two_raw_at_zero m hm ε
  have hx : portX m hm 2 0 + ε = portX m hm 2 0 - Real.cos θ * q 1 := by
    have hh := h0
    rw [hp, hc] at hh
    exact hh
  have heps : ε = -Real.cos θ * q 1 := by nlinarith [hx]
  have hq1lt : q 1 < 0 := by
    by_contra hn
    have hz : q 1 = 0 := le_antisymm hq1 (le_of_not_gt hn)
    have hbad : ε = 0 := by simpa only [hz, mul_zero] using heps
    exact (ne_of_gt hε.1) hbad
  have hcos : 0 < Real.cos θ := by
    by_contra hn
    have hpnonpos : -Real.cos θ * q 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (le_of_not_gt hn)) hq1
    rw [← heps] at hpnonpos
    exact (not_le_of_gt hε.1) hpnonpos
  have hθlower : -Real.pi / 2 < θ := by
    by_contra hn
    have heq : θ = -Real.pi / 2 := le_antisymm (le_of_not_gt hn) hθ.1
    have hc0 : Real.cos θ = 0 := by
      rw [heq]
      simp [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    exact (ne_of_gt hcos) hc0
  have hθupper : θ < 0 := by
    by_contra hn
    have hz : θ = 0 := le_antisymm hθ.2 (le_of_not_gt hn)
    have heq : ε = -q 1 := by
      simpa only [hz, Real.cos_zero, neg_mul, one_mul] using heps
    have hqε : q 1 = -ε := by linarith
    have hrad : SupportedNormalTubeRotation.radiusSq q ≤ (rootRadius m hm)^2 / 4 := by
      change (q 1)^2 + (q 2)^2 ≤ _
      rw [hqε, hq2]
      have hprod : 0 < (rootRadius m hm / 4 - ε) * (rootRadius m hm / 4 + ε) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [sq_nonneg (rootRadius m hm)]
    have hA : quarterAngle m hm 2 0 = Real.pi / 2 := by
      have ha := DoubleTwistSeifertPositivePortMotion.axialCutoff_one m hm 2 0 (by
        rw [abs_zero]
        dsimp [axialPlateauRadius]
        linarith [endRadius_pos m hm (2 : Fin 4), axialPad_pos m hm (2 : Fin 4)])
      simp only [quarterAngle, ha, mul_one]
    have hcut := DoubleTwistSeifertGlobalPortRotation.radialCutoff_one
      (rootRadius m hm) hρ (SupportedNormalTubeRotation.radiusSq q) hrad
    change -(Real.smoothTransition (2 * (1 : ℝ))) * quarterAngle m hm 2 (q 0) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm)
        (SupportedNormalTubeRotation.radiusSq q) = 0 at hz
    rw [hq0, hA, hcut] at hz
    rw [show 2 * (1 : ℝ) = 2 by norm_num] at hz
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)] at hz
    nlinarith [Real.pi_pos]
  have hD : c - p = ![0, 0, Real.sin θ * q 1] := by
    rw [hc, hp]
    ext i
    fin_cases i <;> simp <;> nlinarith [heps]
  have hsin : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθupper
    (by linarith [hθlower, Real.pi_pos])
  refine ⟨hy0, hactive, hq0, hq2, hq1lt, ⟨hθlower, hθupper⟩, hcos, heps, hD, ?_⟩
  rw [hD]
  change 0 < Real.sin θ * q 1
  exact mul_pos_of_neg_of_neg hsin hq1lt

#check exists_capTwo_horizontal_localization
#check exists_capTwo_horizontal_coordinates
#print axioms exists_capTwo_horizontal_localization
#print axioms exists_capTwo_horizontal_coordinates
#print exists_capTwo_horizontal_localization
#print exists_capTwo_horizontal_coordinates
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoHorizontal
