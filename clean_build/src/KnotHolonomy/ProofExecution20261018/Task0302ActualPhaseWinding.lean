import KnotHolonomy.ProofExecution20261018.Task0302
import KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

/-!
# The actual trimmed pre-band relative phase

The original trimmed clock endpoints are inside the first and last cells.
Their bare `fullPhase` values are not zero and `-2πm`.  The actual relative
normal coefficients close because the original `splitBeta` is zero on both
omitted tails and the cosine is positive there.  Only after adding those
constant relative-phase tails is the coefficient interpolation to the bare
full phase a homotopy of closed circle maps.

This file concerns the original pre-band coefficients.  It does not identify
the normal after the port movie with a vector pushforward, or claim the
remaining reference-frame binding, a numerical Gauss value, or full 00.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualPhaseWinding

open KnotHolonomy.Family KnotHolonomy.Geometry
open SmoothTwistBox DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertLensFilling
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertPermutation OrientedCrossingSmoothing
open SeifertPositiveSurfaceSpine
open DoubleTwistSeifertOuterPlanarCarrier (halfCos_strictAntiOn cosine_firstCell cosine_lastCell)
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczCircle IntegralHurewiczEquiv
open TargetLinkingGaussMap TargetSeifertPairing IntegralTorusGaussCycle IntegralHurewiczGaussParameter
open KnotHolonomy.Topology.CircleFundamentalGroup

variable (m : ℕ) (hm : 0 < m)

/-- Exact original trimmed endpoint cosine values; these are small positive
numbers, not the value one of a whole-turn endpoint. -/
theorem trimmed_endpoint_cosines :
    Real.cos (fullPhase m (firstWidthClock m hm zeroWidth)) = firstRadius m hm / 2 ∧
    Real.cos (fullPhase m (lastWidthClock m hm zeroWidth)) = lastRadius m hm / 2 := by
  constructor
  · change cosineCoordinate m (firstWidthClock m hm zeroWidth) = _
    rw [firstWidthClock_cosine]
    dsimp only [zeroWidth]
    rw [capY_zero (firstRadius m hm) (firstRadius_pos m hm), capGap_zero _ _
      (by linarith [firstRadius_pos m hm])]
  · change cosineCoordinate m (lastWidthClock m hm zeroWidth) = _
    rw [lastWidthClock_cosine]
    dsimp only [zeroWidth]
    rw [capY_zero (lastRadius m hm) (lastRadius_pos m hm), capGap_zero _ _
      (by linarith [lastRadius_pos m hm])]

/-- A source audit preventing the untrimmed endpoint formula from being
silently substituted at the actual two port clocks. -/
theorem trimmed_endpoint_phases_not_whole_turns :
    fullPhase m (firstWidthClock m hm zeroWidth) ≠ 0 ∧
    fullPhase m (lastWidthClock m hm zeroWidth) ≠ -2 * Real.pi * (m : ℝ) := by
  have hF := (trimmed_endpoint_cosines m hm).1
  have hL := (trimmed_endpoint_cosines m hm).2
  have hRF : firstRadius m hm ≤ 1 / 64 := targetRadius_le m (zeroHalf m hm)
  have hRL : lastRadius m hm ≤ 1 / 64 := targetRadius_le m (lastHalf m hm)
  constructor
  · intro he
    rw [he, Real.cos_zero] at hF
    linarith
  · intro he
    have hc : Real.cos (-2 * Real.pi * (m : ℝ)) = 1 := by
      rw [show -2 * Real.pi * (m : ℝ) = -((m : ℝ) * (2 * Real.pi)) by ring,
        Real.cos_neg, Real.cos_nat_mul_two_pi]
    rw [he, hc] at hL
    linarith

theorem trimmed_clock_bounds :
    0 < firstWidthClock m hm zeroWidth ∧
    firstWidthClock m hm zeroWidth < 1 / 2 ∧
    2 * (m : ℝ) - 1 / 2 < lastWidthClock m hm zeroWidth ∧
    lastWidthClock m hm zeroWidth < 2 * (m : ℝ) := by
  have hb := widthClock_bounds m hm zeroWidth
  rw [firstClock_eq, lastClock_eq] at hb
  have hL := coarseLower_quarter m hm
  have hR := coarseUpper_quarter m hm
  exact ⟨by linarith [hb.1], hb.2.1, hb.2.2.2.1, by linarith [hb.2.2.2.2]⟩

private theorem threshold_le_first_half_radius : splitThreshold m hm ≤ firstRadius m hm / 2 := by
  linarith [splitThreshold_le_gap m hm, footprintGap_le_firstRadius_half m hm,
    footprintGap_pos m hm]

private theorem threshold_le_last_half_radius : splitThreshold m hm ≤ lastRadius m hm / 2 := by
  linarith [splitThreshold_le_gap m hm, footprintGap_le_lastRadius_half m hm,
    footprintGap_pos m hm]

/-- On the actual omitted first tail, the original cosine is positive and
the original split coefficient is zero.  This uses the real first-cell order. -/
theorem first_tail_cosine_positive_beta_zero (s : ℝ)
    (hs : s ∈ Icc 0 (firstWidthClock m hm zeroWidth)) :
    0 < Real.cos (fullPhase m s) ∧ splitBeta m hm s = 0 := by
  have hb := trimmed_clock_bounds m hm
  have hS : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, hb.2.1]⟩
  have hF : firstWidthClock m hm zeroWidth ∈ Icc (0 : ℝ) 1 :=
    ⟨hb.1.le, by linarith [hb.2.1]⟩
  have hle := halfCos_strictAntiOn.antitoneOn hS hF hs.2
  rw [← cosine_firstCell m hm s hS,
    ← cosine_firstCell m hm (firstWidthClock m hm zeroWidth) hF] at hle
  change Real.cos (fullPhase m (firstWidthClock m hm zeroWidth)) ≤
    Real.cos (fullPhase m s) at hle
  rw [(trimmed_endpoint_cosines m hm).1] at hle
  have hc : 0 < Real.cos (fullPhase m s) := (half_pos (firstRadius_pos m hm)).trans_le hle
  refine ⟨hc, splitBeta_eq_zero m hm s ?_⟩
  rw [abs_of_pos hc]
  exact (threshold_le_first_half_radius m hm).trans hle

/-- The actual omitted last tail has the same constant normalized relative
phase, by the original reflected last-cell formula. -/
theorem last_tail_cosine_positive_beta_zero (s : ℝ)
    (hs : s ∈ Icc (lastWidthClock m hm zeroWidth) (2 * (m : ℝ))) :
    0 < Real.cos (fullPhase m s) ∧ splitBeta m hm s = 0 := by
  have hb := trimmed_clock_bounds m hm
  have hS : s ∈ Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ)) :=
    ⟨by linarith [hs.1, hb.2.2.1], hs.2⟩
  have hL : lastWidthClock m hm zeroWidth ∈ Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ)) :=
    ⟨by linarith [hb.2.2.1], hb.2.2.2.le⟩
  have hS' : 2 * (m : ℝ) - s ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hS.2], by linarith [hS.1]⟩
  have hL' : 2 * (m : ℝ) - lastWidthClock m hm zeroWidth ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hL.2], by linarith [hL.1]⟩
  have hle := halfCos_strictAntiOn.antitoneOn hS' hL' (by linarith [hs.1])
  rw [← cosine_lastCell m hm s hS,
    ← cosine_lastCell m hm (lastWidthClock m hm zeroWidth) hL] at hle
  change Real.cos (fullPhase m (lastWidthClock m hm zeroWidth)) ≤
    Real.cos (fullPhase m s) at hle
  rw [(trimmed_endpoint_cosines m hm).2] at hle
  have hc : 0 < Real.cos (fullPhase m s) := (half_pos (lastRadius_pos m hm)).trans_le hle
  refine ⟨hc, splitBeta_eq_zero m hm s ?_⟩
  rw [abs_of_pos hc]
  exact (threshold_le_last_half_radius m hm).trans hle

/-- Positive length of the literal width-zero pre-band core derivative. -/
def tangentLength (s : ℝ) : ℝ := Real.sqrt (1 + deriv (positiveHeight m hm) s ^ 2)

theorem tangentLength_pos (s : ℝ) : 0 < tangentLength m hm s := by
  apply Real.sqrt_pos.2
  linarith [sq_nonneg (deriv (positiveHeight m hm) s)]

theorem tangentLength_continuous : Continuous (tangentLength m hm) :=
  Real.continuous_sqrt.comp (continuous_const.add
    (((positiveHeight_smooth m hm).continuous_deriv (by norm_num)).pow 2))

/-- The two original unnormalized normal coefficients in the ordered frame
`(T × e_y, T × (T × e_y))`, written as one complex number. -/
def relativeCoefficients (s : ℝ) : ℂ :=
  ⟨tangentLength m hm s * Real.cos (fullPhase m s),
    splitBeta m hm s * Real.sin (fullPhase m s)⟩

/-- Only the two positive/zero scalar factors are interpolated; the original
phase and original beta are used without a root plateau assumption. -/
def coefficientInterpolation (q : unitInterval × ℝ) : ℂ :=
  ⟨((1 - (q.1 : ℝ)) * tangentLength m hm q.2 + (q.1 : ℝ)) * Real.cos (fullPhase m q.2),
    ((1 - (q.1 : ℝ)) * splitBeta m hm q.2 + (q.1 : ℝ)) * Real.sin (fullPhase m q.2)⟩

theorem coefficientInterpolation_ne_zero (q : unitInterval × ℝ) :
    coefficientInterpolation m hm q ≠ 0 := by
  intro he
  have hRe := congrArg Complex.re he
  have hIm := congrArg Complex.im he
  change ((1 - (q.1 : ℝ)) * tangentLength m hm q.2 + (q.1 : ℝ)) *
    Real.cos (fullPhase m q.2) = 0 at hRe
  change ((1 - (q.1 : ℝ)) * splitBeta m hm q.2 + (q.1 : ℝ)) *
    Real.sin (fullPhase m q.2) = 0 at hIm
  have hA : 0 < (1 - (q.1 : ℝ)) * tangentLength m hm q.2 + (q.1 : ℝ) := by
    have ht := q.1.property
    have ha := tangentLength_pos m hm q.2
    by_cases ht1 : (q.1 : ℝ) = 1
    · rw [ht1]
      norm_num
    · have htp : 0 < 1 - (q.1 : ℝ) := by
        exact sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      exact add_pos_of_pos_of_nonneg (mul_pos htp ha) ht.1
  have hc : Real.cos (fullPhase m q.2) = 0 := (mul_eq_zero.mp hRe).resolve_left hA.ne'
  rw [splitBeta_eq_one_of_cos_zero m hm q.2 hc] at hIm
  have hsin : Real.sin (fullPhase m q.2) = 0 := by
    simpa only [mul_one, sub_add_cancel, one_mul] using hIm
  have hcircle := Real.sin_sq_add_cos_sq (fullPhase m q.2)
  rw [hsin, hc] at hcircle
  norm_num at hcircle

theorem relativeCoefficients_ne_zero (s : ℝ) : relativeCoefficients m hm s ≠ 0 := by
  simpa only [coefficientInterpolation, relativeCoefficients, Set.Icc.coe_zero,
    sub_zero, one_mul, add_zero] using coefficientInterpolation_ne_zero m hm (0, s)

private theorem interpolation_continuous : Continuous (coefficientInterpolation m hm) := by
  have ht : Continuous (fun q : unitInterval × ℝ => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ha : Continuous (fun q : unitInterval × ℝ => tangentLength m hm q.2) :=
    (tangentLength_continuous m hm).comp continuous_snd
  have hb : Continuous (fun q : unitInterval × ℝ => splitBeta m hm q.2) :=
    (splitBeta_smooth m hm).continuous.comp continuous_snd
  have hc : Continuous (fun q : unitInterval × ℝ => Real.cos (fullPhase m q.2)) :=
    (actualPhase_smooth m).cos.continuous.comp continuous_snd
  have hs : Continuous (fun q : unitInterval × ℝ => Real.sin (fullPhase m q.2)) :=
    (actualPhase_smooth m).sin.continuous.comp continuous_snd
  have h : Continuous (fun q : unitInterval × ℝ =>
      ((((1 - (q.1 : ℝ)) * tangentLength m hm q.2 + (q.1 : ℝ)) *
          Real.cos (fullPhase m q.2) : ℝ) : ℂ) +
        ((((1 - (q.1 : ℝ)) * splitBeta m hm q.2 + (q.1 : ℝ)) *
          Real.sin (fullPhase m q.2) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp ((((continuous_const.sub ht).mul ha).add ht).mul hc)).add
      ((Complex.continuous_ofReal.comp ((((continuous_const.sub ht).mul hb).add ht).mul hs)).mul continuous_const)
  convert h using 1
  funext q
  apply Complex.ext <;> simp only [coefficientInterpolation, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]

private def normalizeComplex (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private theorem normalizeComplex_positive (a : ℝ) (ha : 0 < a) :
    normalizeComplex (a : ℂ) (by exact_mod_cast ha.ne') = 1 := by
  apply Circle.ext
  change ‖(a : ℂ)‖⁻¹ • (a : ℂ) = 1
  rw [Complex.norm_of_nonneg ha.le]
  rw [Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (by exact_mod_cast ha.ne')

private theorem normalizeComplex_coe (z : Circle) :
    normalizeComplex z z.coe_ne_zero = z := by
  apply Circle.ext
  simp only [normalizeComplex, z.norm_coe, inv_one, one_smul]

/-- The normalized interpolation is a jointly continuous, everywhere defined
actual circle-valued family. -/
def normalizedCoefficientInterpolation : C(unitInterval × ℝ, Circle) where
  toFun q := normalizeComplex (coefficientInterpolation m hm q) (coefficientInterpolation_ne_zero m hm q)
  continuous_toFun :=
    (((interpolation_continuous m hm).norm.inv₀ (fun q => norm_ne_zero_iff.mpr
      (coefficientInterpolation_ne_zero m hm q))).smul (interpolation_continuous m hm)).subtype_mk _

def relativePhase : C(ℝ, Circle) :=
  (normalizedCoefficientInterpolation m hm).comp ⟨fun s => (0, s), continuous_const.prodMk continuous_id⟩

theorem relativePhase_coe (s : ℝ) :
    (relativePhase m hm s : ℂ) = ‖relativeCoefficients m hm s‖⁻¹ • relativeCoefficients m hm s := by
  have he : coefficientInterpolation m hm (0, s) = relativeCoefficients m hm s := by
    apply Complex.ext <;> simp only [coefficientInterpolation, relativeCoefficients,
      Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
  change ‖coefficientInterpolation m hm (0, s)‖⁻¹ • coefficientInterpolation m hm (0, s) = _
  rw [he]

theorem normalizedCoefficientInterpolation_zero (s : ℝ) :
    normalizedCoefficientInterpolation m hm (0, s) = relativePhase m hm s := rfl

theorem normalizedCoefficientInterpolation_one (s : ℝ) :
    normalizedCoefficientInterpolation m hm (1, s) = Circle.exp (fullPhase m s) := by
  have he : coefficientInterpolation m hm (1, s) = (Circle.exp (fullPhase m s) : ℂ) := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [coefficientInterpolation, Set.Icc.coe_one,
      sub_self, zero_mul, zero_add, one_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.mul_im, mul_zero, add_zero, mul_one]
  change normalizeComplex (coefficientInterpolation m hm (1, s))
    (coefficientInterpolation_ne_zero m hm (1, s)) = _
  simp only [he]
  exact normalizeComplex_coe _

private theorem relativePhase_eq_one (s : ℝ) (hc : 0 < Real.cos (fullPhase m s))
    (hβ : splitBeta m hm s = 0) : relativePhase m hm s = 1 := by
  have he : coefficientInterpolation m hm (0, s) =
      ((tangentLength m hm s * Real.cos (fullPhase m s) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [coefficientInterpolation, hβ, Set.Icc.coe_zero,
      sub_zero, one_mul, add_zero, zero_mul, Complex.ofReal_re, Complex.ofReal_im]
  change normalizeComplex (coefficientInterpolation m hm (0, s))
    (coefficientInterpolation_ne_zero m hm (0, s)) = _
  simp only [he]
  exact normalizeComplex_positive _ (mul_pos (tangentLength_pos m hm s) hc)

theorem relativePhase_first_tail (s : ℝ) (hs : s ∈ Icc 0 (firstWidthClock m hm zeroWidth)) :
    relativePhase m hm s = 1 :=
  relativePhase_eq_one m hm s (first_tail_cosine_positive_beta_zero m hm s hs).1
    (first_tail_cosine_positive_beta_zero m hm s hs).2

theorem relativePhase_last_tail (s : ℝ) (hs : s ∈ Icc (lastWidthClock m hm zeroWidth) (2 * (m : ℝ))) :
    relativePhase m hm s = 1 :=
  relativePhase_eq_one m hm s (last_tail_cosine_positive_beta_zero m hm s hs).1
    (last_tail_cosine_positive_beta_zero m hm s hs).2

/-- The literal affine clock used by the original width-zero band core. -/
def trimmedClock (t : unitInterval) : ℝ :=
  firstWidthClock m hm zeroWidth +
    (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ)

/-- This closed loop uses the actual trimmed clock and original relative
coefficients, whose two normalized endpoints were proved to be one. -/
def trimmedRelativeLoop : Path (1 : Circle) 1 where
  toFun t := relativePhase m hm (trimmedClock m hm t)
  continuous_toFun := (relativePhase m hm).continuous.comp (by unfold trimmedClock; fun_prop)
  source' := by
    simp only [trimmedClock, Set.Icc.coe_zero, mul_zero, add_zero]
    exact relativePhase_first_tail m hm _ ⟨(trimmed_clock_bounds m hm).1.le, le_rfl⟩
  target' := by
    simp only [trimmedClock, Set.Icc.coe_one, mul_one, add_sub_cancel]
    exact relativePhase_last_tail m hm _ ⟨le_rfl, (trimmed_clock_bounds m hm).2.2.2.le⟩

def fullRelativeLoop : Path (1 : Circle) 1 where
  toFun t := relativePhase m hm (2 * (m : ℝ) * (t : ℝ))
  continuous_toFun := (relativePhase m hm).continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by
    simp only [Set.Icc.coe_zero, mul_zero]
    exact relativePhase_first_tail m hm _ ⟨le_rfl, (trimmed_clock_bounds m hm).1.le⟩
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    exact relativePhase_last_tail m hm _ ⟨(trimmed_clock_bounds m hm).2.2.2.le, le_rfl⟩

private def tailExpansionClock (q : unitInterval × unitInterval) : ℝ :=
  (1 - (q.1 : ℝ)) * trimmedClock m hm q.2 +
    (q.1 : ℝ) * (2 * (m : ℝ) * (q.2 : ℝ))

/-- Expanding only the two constant relative-phase tails is an actual based
homotopy.  No whole-turn value is substituted at either trimmed endpoint. -/
def trimmedToFullRelativeHomotopy : (trimmedRelativeLoop m hm).Homotopy (fullRelativeLoop m hm) where
  toFun q := relativePhase m hm (tailExpansionClock m hm q)
  continuous_toFun := (relativePhase m hm).continuous.comp
    (by unfold tailExpansionClock trimmedClock; fun_prop)
  map_zero_left t := by
    simp only [tailExpansionClock, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  map_one_left t := by
    simp only [tailExpansionClock, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rfl
  prop' τ t ht := by
    rcases ht with rfl | ht
    · change relativePhase m hm (tailExpansionClock m hm (τ, 0)) = (trimmedRelativeLoop m hm) 0
      rw [Path.source]
      apply relativePhase_first_tail
      simp only [tailExpansionClock, trimmedClock, Set.Icc.coe_zero, mul_zero, add_zero]
      have hL := (trimmed_clock_bounds m hm).1.le
      constructor
      · exact mul_nonneg (sub_nonneg.mpr τ.property.2) hL
      · nlinarith [mul_nonneg τ.property.1 hL]
    · have ht1 : t = 1 := ht
      subst t
      change relativePhase m hm (tailExpansionClock m hm (τ, 1)) = (trimmedRelativeLoop m hm) 1
      rw [Path.target]
      apply relativePhase_last_tail
      simp only [tailExpansionClock, trimmedClock, Set.Icc.coe_one, mul_one, add_sub_cancel]
      have hR := (trimmed_clock_bounds m hm).2.2.2.le
      have hdiff : 0 ≤ 2 * (m : ℝ) - lastWidthClock m hm zeroWidth := sub_nonneg.mpr hR
      constructor
      · nlinarith [mul_nonneg τ.property.1 hdiff]
      · nlinarith [mul_nonneg (sub_nonneg.mpr τ.property.2) hdiff]

/-- These are the untrimmed, literal full-phase endpoint identities. -/
theorem untrimmed_fullPhase_endpoints :
    fullPhase m 0 = 0 ∧ fullPhase m (2 * (m : ℝ)) = -(m : ℝ) * (2 * Real.pi) := by
  constructor
  · exact pairPhase_left_collar m (-1) (-1) le_rfl
  · rw [fullPhase, pairPhase_right_collar m (-1) (-1) le_rfl]
    ring

private theorem fullPhase_exp_endpoints :
    Circle.exp (fullPhase m 0) = 1 ∧ Circle.exp (fullPhase m (2 * (m : ℝ))) = 1 := by
  rw [(untrimmed_fullPhase_endpoints m).1, (untrimmed_fullPhase_endpoints m).2]
  constructor
  · exact Circle.exp_zero
  · simpa only [Int.cast_neg, Int.cast_natCast] using Circle.exp_int_mul_two_pi (-(m : ℤ))

/-- The original smooth phase on the whole original schedule. -/
def fullPhaseLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (fullPhase m (2 * (m : ℝ) * (t : ℝ)))
  continuous_toFun := Circle.exp.continuous.comp ((actualPhase_smooth m).continuous.comp
    (continuous_const.mul continuous_subtype_val))
  source' := by simpa only [Set.Icc.coe_zero, mul_zero] using (fullPhase_exp_endpoints m).1
  target' := by simpa only [Set.Icc.coe_one, mul_one] using (fullPhase_exp_endpoints m).2

private theorem normalizedInterpolation_eq_one (τ : unitInterval) (s : ℝ)
    (hc : Real.cos (fullPhase m s) = 1) (hs : Real.sin (fullPhase m s) = 0) :
    normalizedCoefficientInterpolation m hm (τ, s) = 1 := by
  have hA : 0 < (1 - (τ : ℝ)) * tangentLength m hm s + (τ : ℝ) := by
    by_cases ht1 : (τ : ℝ) = 1
    · rw [ht1]; norm_num
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne τ.property.2 ht1)) (tangentLength_pos m hm s)) τ.property.1
  have he : coefficientInterpolation m hm (τ, s) =
      (((1 - (τ : ℝ)) * tangentLength m hm s + (τ : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [coefficientInterpolation, hc, hs, mul_one, mul_zero,
      Complex.ofReal_re, Complex.ofReal_im]
  change normalizeComplex (coefficientInterpolation m hm (τ, s))
    (coefficientInterpolation_ne_zero m hm (τ, s)) = _
  simp only [he]
  exact normalizeComplex_positive _ hA

private theorem interpolation_untrimmed_endpoints (τ : unitInterval) :
    normalizedCoefficientInterpolation m hm (τ, 0) = 1 ∧
    normalizedCoefficientInterpolation m hm (τ, 2 * (m : ℝ)) = 1 := by
  constructor
  · apply normalizedInterpolation_eq_one
    · rw [(untrimmed_fullPhase_endpoints m).1, Real.cos_zero]
    · rw [(untrimmed_fullPhase_endpoints m).1, Real.sin_zero]
  · apply normalizedInterpolation_eq_one
    · rw [(untrimmed_fullPhase_endpoints m).2, neg_mul, Real.cos_neg, Real.cos_nat_mul_two_pi]
    · have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
        simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 m
      rw [(untrimmed_fullPhase_endpoints m).2, neg_mul, Real.sin_neg, hsin, neg_zero]

/-- Only on the untrimmed schedule does the coefficient interpolation have
fixed closed endpoints.  It yields the actual bare full-phase loop. -/
def fullRelativeToPhaseHomotopy : (fullRelativeLoop m hm).Homotopy (fullPhaseLoop m) where
  toFun q := normalizedCoefficientInterpolation m hm (q.1, 2 * (m : ℝ) * (q.2 : ℝ))
  continuous_toFun := (normalizedCoefficientInterpolation m hm).continuous.comp
    (continuous_fst.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  map_zero_left t := rfl
  map_one_left t := normalizedCoefficientInterpolation_one m hm _
  prop' τ t ht := by
    rcases ht with rfl | ht
    · change normalizedCoefficientInterpolation m hm (τ, 2 * (m : ℝ) * (0 : ℝ)) =
        (fullRelativeLoop m hm) 0
      rw [mul_zero, Path.source]
      exact (interpolation_untrimmed_endpoints m hm τ).1
    · have ht1 : t = 1 := ht
      subst t
      change normalizedCoefficientInterpolation m hm (τ, 2 * (m : ℝ) * (1 : ℝ)) =
        (fullRelativeLoop m hm) 1
      rw [mul_one, Path.target]
      exact (interpolation_untrimmed_endpoints m hm τ).2

/-- The explicit standard integral winding loop, using the original
counterclockwise exponential convention. -/
def standardWindingLoop (n : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp ((n : ℝ) * (2 * Real.pi) * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp only [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
  target' := by simpa only [Set.Icc.coe_one, mul_one] using Circle.exp_int_mul_two_pi n

/-- Interpolate the actual real lift, with both endpoint lift values fixed.
The orientation is the original increasing source clock. -/
def fullPhaseToStandardHomotopy : (fullPhaseLoop m).Homotopy (standardWindingLoop (-(m : ℤ))) where
  toFun q := Circle.exp ((1 - (q.1 : ℝ)) * fullPhase m (2 * (m : ℝ) * (q.2 : ℝ)) +
    (q.1 : ℝ) * (-(m : ℝ) * (2 * Real.pi) * (q.2 : ℝ)))
  continuous_toFun := Circle.exp.continuous.comp (by
    have hφ : Continuous (fun q : unitInterval × unitInterval =>
      fullPhase m (2 * (m : ℝ) * (q.2 : ℝ))) :=
      (actualPhase_smooth m).continuous.comp (by fun_prop)
    fun_prop)
  map_zero_left t := by
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  map_one_left t := by
    simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    simp only [standardWindingLoop, Int.cast_neg, Int.cast_natCast]
    rfl
  prop' τ t ht := by
    rcases ht with rfl | ht
    · change Circle.exp ((1 - (τ : ℝ)) * fullPhase m (2 * (m : ℝ) * 0) +
        (τ : ℝ) * (-(m : ℝ) * (2 * Real.pi) * 0)) = (fullPhaseLoop m) 0
      rw [mul_zero, mul_zero, mul_zero, add_zero, (untrimmed_fullPhase_endpoints m).1,
        mul_zero, Circle.exp_zero, Path.source]
    · have ht1 : t = 1 := ht
      subst t
      change Circle.exp ((1 - (τ : ℝ)) * fullPhase m (2 * (m : ℝ) * 1) +
        (τ : ℝ) * (-(m : ℝ) * (2 * Real.pi) * 1)) = (fullPhaseLoop m) 1
      rw [mul_one, mul_one, (untrimmed_fullPhase_endpoints m).2, Path.target]
      convert (fullPhase_exp_endpoints m).2 using 1
      congr 1
      rw [(untrimmed_fullPhase_endpoints m).2]
      ring

/-- Actual normalized trimmed pre-band coefficients, with literal source
orientation, are based homotopic to the standard negative-m circle loop. -/
def trimmedRelativeToStandardHomotopy :
    (trimmedRelativeLoop m hm).Homotopy (standardWindingLoop (-(m : ℤ))) :=
  (trimmedToFullRelativeHomotopy m hm).trans
    ((fullRelativeToPhaseHomotopy m hm).trans (fullPhaseToStandardHomotopy m))

private def standardWindingLift (n : ℤ) : Path (0 : ℝ) ((n : ℝ) * (2 * Real.pi)) where
  toFun t := (n : ℝ) * (2 * Real.pi) * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val
  source' := by simp only [Set.Icc.coe_zero, mul_zero]
  target' := by simp only [Set.Icc.coe_one, mul_one]

private def windingFiber (n : ℤ) : Circle.exp ⁻¹' ({1} : Set Circle) :=
  ⟨(n : ℝ) * (2 * Real.pi), Circle.exp_int_mul_two_pi n⟩

private theorem standardWinding_monodromy (n : ℤ) :
    Circle.isCoveringMap_exp.monodromy
      (FundamentalGroup.fromPath ⟦standardWindingLoop n⟧) zeroFiber = windingFiber n := by
  have hLift : (standardWindingLift n).toContinuousMap =
      Circle.isCoveringMap_exp.liftPath (standardWindingLoop n) 0 (by simp) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    constructor
    · rfl
    · exact (standardWindingLift n).source
  apply Subtype.ext
  change Circle.isCoveringMap_exp.liftPath (standardWindingLoop n) 0 _ 1 =
    (n : ℝ) * (2 * Real.pi)
  rw [← hLift]
  exact (standardWindingLift n).target

private theorem standardWinding_pi1_coordinate (n : ℤ) :
    circlePi1EquivInt (FundamentalGroup.fromPath ⟦standardWindingLoop n⟧) = Multiplicative.ofAdd n := by
  have hdeck : fundamentalGroupEquivDeckOpp (FundamentalGroup.fromPath ⟦standardWindingLoop n⟧) =
      MulOpposite.op (Multiplicative.ofAdd (intDeckEquiv n)) := by
    change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroFiber
      (FundamentalGroup.fromPath ⟦standardWindingLoop n⟧) = _
    apply Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    rw [standardWinding_monodromy]
    change (intDeckEquiv n : ℝ) + 0 = (n : ℝ) * (2 * Real.pi)
    rw [intDeckEquiv_coe, zsmul_eq_mul, add_zero]
  simp only [circlePi1EquivInt, MulEquiv.trans_apply, hdeck]
  change Multiplicative.ofAdd (intDeckEquiv.symm (intDeckEquiv n)) = Multiplicative.ofAdd n
  rw [intDeckEquiv.symm_apply_apply]

/-- Native integer H₁, calculated through the actual exponential-cover lift,
with the same positive generator as `circleH1CoordinatesZ_positive`. -/
theorem standardWindingLoop_H1_coordinate (n : ℤ) :
    circleH1CoordinatesZ (loopClassZ (standardWindingLoop n)) = n := by
  rw [← degreeOneHurewiczZ_loop (1 : Circle) (standardWindingLoop n)]
  change circleAbelianCoordinatesZ
    ((degreeOneHurewiczZ (1 : Circle)).symm
      ((degreeOneHurewiczZ (1 : Circle))
        (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦standardWindingLoop n⟧))))) = n
  rw [LinearEquiv.symm_apply_apply]
  change Multiplicative.toAdd ((Abelianization.equivOfComm (H := Multiplicative ℤ)).symm
    (circlePi1EquivInt.abelianizationCongr
      (Abelianization.of (FundamentalGroup.fromPath ⟦standardWindingLoop n⟧)))) = n
  rw [abelianizationCongr_of, standardWinding_pi1_coordinate]
  rfl

/-- The original trimmed pre-band relative coefficients have integer winding
`-m`.  The actual constant tails and closed homotopies supply the claim. -/
theorem trimmedRelativeLoop_H1_coordinate :
    circleH1CoordinatesZ (loopClassZ (trimmedRelativeLoop m hm)) = -(m : ℤ) := by
  rw [loopClassZ_homotopy (trimmedRelativeToStandardHomotopy m hm)]
  exact standardWindingLoop_H1_coordinate _

/-- Literal native integer homology class equality, with no assigned winding
certificate and the frozen positive-circle generator. -/
theorem trimmedRelativeLoop_H1_class :
    loopClassZ (trimmedRelativeLoop m hm) = -(m : ℤ) • loopClassZ positiveLoop := by
  apply circleH1CoordinatesZ.injective
  rw [trimmedRelativeLoop_H1_coordinate, map_zsmul, circleH1CoordinatesZ_positive]
  simp only [smul_eq_mul, mul_one]

/-- The original period-one circle factory applied to the actual normalized
trimmed coefficient loop. -/
def trimmedRelativeCircle : C(LoopCircle, Circle) := closedLoopMap (trimmedRelativeLoop m hm)

theorem trimmedRelativeCircle_apply (t : unitInterval) :
    trimmedRelativeCircle m hm ((t : ℝ) : LoopCircle) =
      relativePhase m hm (trimmedClock m hm t) := by
  change closedLoopMap (trimmedRelativeLoop m hm) ((t : ℝ) : LoopCircle) = _
  rw [closedLoopMap_apply]
  rfl

/-- The same actual homotopy descends to the unchanged period-one source
circle; no new source period or orientation is introduced. -/
def trimmedRelativeCircleHomotopy :
    (trimmedRelativeCircle m hm).Homotopy
      (closedLoopMap (standardWindingLoop (-(m : ℤ)))) :=
  closedLoopMapHomotopy (trimmedRelativeToStandardHomotopy m hm)

end KnotHolonomy.ProofExecution20261018.Task0302.ActualPhaseWinding
