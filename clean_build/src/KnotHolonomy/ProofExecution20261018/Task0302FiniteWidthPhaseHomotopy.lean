import KnotHolonomy.ProofExecution20261018.Task0302UniformPhaseBowlAvoidance
import KnotHolonomy.ProofExecution20261018.Task0302CollaredPhaseHomotopy

/-!
# Actual finite-width raw phase to the collared standard phase

The source is the normalized ORIGINAL raw coefficient at the actual
off-center expanded clock.  The three stages shrink the physical width
in that clock, stretch only the real coefficient by a positive factor,
and use the frozen collared phase homotopy.  The same internally supplied
positive collars are fixed through all stages.  No geometric separation
or Gauss H2 conclusion is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.FiniteWidthPhaseHomotopy

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox SeifertPositiveSurfaceSpine
open DoubleTwistSeifertBandLocalGeometry
open ActualBandTransverseFrame ActualPhaseWinding CollaredPhaseHomotopy UniformPhaseBowlAvoidance

variable (m : ℕ) (hm : 0 < m)

def finiteCollarWidth : ℝ := Classical.choose (exists_actual_thick_phase_collar m hm)

private theorem finiteCollarWidth_spec :
    0 < finiteCollarWidth m hm ∧ finiteCollarWidth m hm < phaseCollarWidth m hm ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (t : unitInterval) (y : ℝ),
        ((t : ℝ) ≤ finiteCollarWidth m hm ∨ 1 - finiteCollarWidth m hm ≤ (t : ℝ)) → |y| < δ →
          splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm t y)) ∧
          splitBeta m hm (expandedClock m hm t y) = 0 ∧
          relativePhase m hm (expandedClock m hm t y) = 1 :=
  Classical.choose_spec (exists_actual_thick_phase_collar m hm)

theorem finiteCollarWidth_pos : 0 < finiteCollarWidth m hm := (finiteCollarWidth_spec m hm).1

theorem finiteCollarWidth_lt_phase : finiteCollarWidth m hm < phaseCollarWidth m hm :=
  (finiteCollarWidth_spec m hm).2.1

theorem finiteCollarWidth_lt_quarter : finiteCollarWidth m hm < 1 / 4 :=
  (finiteCollarWidth_lt_phase m hm).trans_le (phaseCollarWidth_le_quarter m hm)

def finiteWidthBound : ℝ := Classical.choose (finiteCollarWidth_spec m hm).2.2

private theorem finiteWidthBound_spec :
    0 < finiteWidthBound m hm ∧ ∀ (t : unitInterval) (y : ℝ),
      ((t : ℝ) ≤ finiteCollarWidth m hm ∨ 1 - finiteCollarWidth m hm ≤ (t : ℝ)) →
        |y| < finiteWidthBound m hm →
          splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm t y)) ∧
          splitBeta m hm (expandedClock m hm t y) = 0 ∧
          relativePhase m hm (expandedClock m hm t y) = 1 :=
  Classical.choose_spec (finiteCollarWidth_spec m hm).2.2

theorem finiteWidthBound_pos : 0 < finiteWidthBound m hm := (finiteWidthBound_spec m hm).1

/-- Closed positive collars, including their inner boundaries. -/
def finitePhaseCollar : Set unitInterval :=
  {t | (t : ℝ) ≤ finiteCollarWidth m hm ∨ 1 - finiteCollarWidth m hm ≤ (t : ℝ)}

def finiteOpenCollar : Set unitInterval :=
  {t | (t : ℝ) < finiteCollarWidth m hm ∨ 1 - finiteCollarWidth m hm < (t : ℝ)}

theorem finiteOpenCollar_isOpen : IsOpen (finiteOpenCollar m hm) :=
  (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)

theorem finiteOpenCollar_subset : finiteOpenCollar m hm ⊆ finitePhaseCollar m hm := by
  intro t ht
  exact ht.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)

theorem finiteOpenCollar_endpoints :
    (0 : unitInterval) ∈ finiteOpenCollar m hm ∧ 1 ∈ finiteOpenCollar m hm := by
  constructor
  · exact Or.inl (finiteCollarWidth_pos m hm)
  · right
    change 1 - finiteCollarWidth m hm < 1
    linarith [finiteCollarWidth_pos m hm]

theorem finitePhaseCollar_subset_phaseCollar : finitePhaseCollar m hm ⊆ phaseCollar m hm := by
  intro t ht
  rcases ht with ht | ht
  · exact Or.inl (ht.trans_lt (finiteCollarWidth_lt_phase m hm))
  · right
    linarith [finiteCollarWidth_lt_phase m hm]

theorem actual_finite_collar_margin (t : unitInterval) (y : ℝ)
    (ht : t ∈ finitePhaseCollar m hm) (hy : |y| < finiteWidthBound m hm) :
    splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm t y)) :=
  ((finiteWidthBound_spec m hm).2 t y ht hy).1

private theorem normalize_positive_real (a : ℝ) (ha : 0 < a) :
    ‖(a : ℂ)‖⁻¹ • (a : ℂ) = 1 := by
  rw [Complex.norm_of_nonneg ha.le, Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (by exact_mod_cast ha.ne')

theorem rawPhase_eq_one_of_threshold_lt (s : ℝ)
    (hs : splitThreshold m hm < Real.cos (fullPhase m s)) : rawPhase m hm s = 1 := by
  have hc := (splitThreshold_pos m hm).trans hs
  have hb := (relativePhase_eq_one_of_threshold_lt m hm s hs).1
  have he : rawCoefficients m hm s = ((Real.cos (fullPhase m s) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [rawCoefficients, hb, zero_mul,
      Complex.ofReal_re, Complex.ofReal_im]
  apply Circle.ext
  rw [rawPhase_coe, he]
  exact normalize_positive_real _ hc

theorem actual_finite_rawPhase_collar (t : unitInterval) (y : ℝ)
    (ht : t ∈ finitePhaseCollar m hm) (hy : |y| < finiteWidthBound m hm) :
    rawPhase m hm (expandedClock m hm t y) = 1 :=
  rawPhase_eq_one_of_threshold_lt m hm _ (actual_finite_collar_margin m hm t y ht hy)

/-- Only the real transverse coordinate is stretched, through positive
scales.  The ORIGINAL beta in the imaginary coordinate is unchanged. -/
def realCoordinateScale (q : unitInterval × ℝ) : ℝ :=
  (1 - (q.1 : ℝ)) + (q.1 : ℝ) * tangentLength m hm q.2

theorem realCoordinateScale_pos (q : unitInterval × ℝ) : 0 < realCoordinateScale m hm q := by
  by_cases ht : (q.1 : ℝ) = 0
  · simp [realCoordinateScale, ht]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr q.1.property.2)
      (mul_pos (lt_of_le_of_ne q.1.property.1 (Ne.symm ht)) (tangentLength_pos m hm q.2))

def rawRelativeCoefficients (q : unitInterval × ℝ) : ℂ :=
  ⟨realCoordinateScale m hm q * Real.cos (fullPhase m q.2),
    splitBeta m hm q.2 * Real.sin (fullPhase m q.2)⟩

theorem rawRelativeCoefficients_ne_zero (q : unitInterval × ℝ) :
    rawRelativeCoefficients m hm q ≠ 0 := by
  intro he
  have hR := congrArg Complex.re he
  have hI := congrArg Complex.im he
  change realCoordinateScale m hm q * Real.cos (fullPhase m q.2) = 0 at hR
  change splitBeta m hm q.2 * Real.sin (fullPhase m q.2) = 0 at hI
  apply rawCoefficients_ne_zero m hm q.2
  apply Complex.ext
  · exact (mul_eq_zero.mp hR).resolve_left (realCoordinateScale_pos m hm q).ne'
  · exact hI

private theorem rawRelativeCoefficients_continuous : Continuous (rawRelativeCoefficients m hm) := by
  have hA : Continuous (realCoordinateScale m hm) := by
    have ht : Continuous (fun q : unitInterval × ℝ => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact (continuous_const.sub ht).add (ht.mul ((tangentLength_continuous m hm).comp continuous_snd))
  have hc : Continuous (fun q : unitInterval × ℝ => Real.cos (fullPhase m q.2)) :=
    (actualPhase_smooth m).cos.continuous.comp continuous_snd
  have hs : Continuous (fun q : unitInterval × ℝ => Real.sin (fullPhase m q.2)) :=
    (actualPhase_smooth m).sin.continuous.comp continuous_snd
  have hb : Continuous (fun q : unitInterval × ℝ => splitBeta m hm q.2) :=
    (splitBeta_smooth m hm).continuous.comp continuous_snd
  have h : Continuous (fun q : unitInterval × ℝ =>
      (((realCoordinateScale m hm q * Real.cos (fullPhase m q.2) : ℝ) : ℂ)) +
        (((splitBeta m hm q.2 * Real.sin (fullPhase m q.2) : ℝ) : ℂ)) * Complex.I) :=
    (Complex.continuous_ofReal.comp (hA.mul hc)).add
      ((Complex.continuous_ofReal.comp (hb.mul hs)).mul continuous_const)
  convert h using 1
  funext q
  apply Complex.ext <;> simp only [rawRelativeCoefficients, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]

theorem rawRelativeCoefficients_zero (s : ℝ) :
    rawRelativeCoefficients m hm (0, s) = rawCoefficients m hm s := by
  apply Complex.ext <;> simp only [rawRelativeCoefficients, realCoordinateScale, rawCoefficients,
    Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_mul]

theorem rawRelativeCoefficients_one (s : ℝ) :
    rawRelativeCoefficients m hm (1, s) = relativeCoefficients m hm s := by
  apply Complex.ext <;> simp only [rawRelativeCoefficients, realCoordinateScale, relativeCoefficients,
    Set.Icc.coe_one, sub_self, one_mul, zero_add]

def rawToRelativePhase : C(unitInterval × ℝ, Circle) where
  toFun q := ⟨‖rawRelativeCoefficients m hm q‖⁻¹ • rawRelativeCoefficients m hm q, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rawRelativeCoefficients_ne_zero m hm q))]⟩
  continuous_toFun :=
    (((rawRelativeCoefficients_continuous m hm).norm.inv₀ (fun q =>
      norm_ne_zero_iff.mpr (rawRelativeCoefficients_ne_zero m hm q))).smul
        (rawRelativeCoefficients_continuous m hm)).subtype_mk _

theorem rawToRelativePhase_zero (s : ℝ) : rawToRelativePhase m hm (0, s) = rawPhase m hm s := by
  apply Circle.ext
  change ‖rawRelativeCoefficients m hm (0, s)‖⁻¹ • rawRelativeCoefficients m hm (0, s) = _
  rw [rawRelativeCoefficients_zero, rawPhase_coe]

theorem rawToRelativePhase_one (s : ℝ) : rawToRelativePhase m hm (1, s) = relativePhase m hm s := by
  apply Circle.ext
  change ‖rawRelativeCoefficients m hm (1, s)‖⁻¹ • rawRelativeCoefficients m hm (1, s) = _
  rw [rawRelativeCoefficients_one, relativePhase_coe]

theorem rawToRelativePhase_fixed (τ : unitInterval) (s : ℝ)
    (hs : splitThreshold m hm < Real.cos (fullPhase m s)) : rawToRelativePhase m hm (τ, s) = 1 := by
  have hc := (splitThreshold_pos m hm).trans hs
  have hb := (relativePhase_eq_one_of_threshold_lt m hm s hs).1
  have hp := mul_pos (realCoordinateScale_pos m hm (τ, s)) hc
  have he : rawRelativeCoefficients m hm (τ, s) =
      ((realCoordinateScale m hm (τ, s) * Real.cos (fullPhase m s) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [rawRelativeCoefficients, hb, zero_mul,
      Complex.ofReal_re, Complex.ofReal_im]
  apply Circle.ext
  change ‖rawRelativeCoefficients m hm (τ, s)‖⁻¹ • rawRelativeCoefficients m hm (τ, s) = 1
  rw [he]
  exact normalize_positive_real _ hp

private theorem finitePhaseCollar_endpoints :
    (0 : unitInterval) ∈ finitePhaseCollar m hm ∧ 1 ∈ finitePhaseCollar m hm :=
  ⟨finiteOpenCollar_subset m hm (finiteOpenCollar_endpoints m hm).1,
    finiteOpenCollar_subset m hm (finiteOpenCollar_endpoints m hm).2⟩

private theorem zero_mem_finite_width : |(0 : ℝ)| < finiteWidthBound m hm := by
  simpa only [abs_zero] using finiteWidthBound_pos m hm

/-- The actual normalized raw phase at the original FINITE physical width.
Its two endpoints are one by the internally supplied actual thick collar. -/
def actualFiniteRawLoop (y : ℝ) (hy : |y| < finiteWidthBound m hm) : Path (1 : Circle) 1 where
  toFun t := rawPhase m hm (expandedClock m hm t y)
  continuous_toFun := by
    have hc : Continuous (fun t : unitInterval => expandedClock m hm t y) :=
      Continuous.comp' (f := fun t : unitInterval => (t, y))
        (g := fun q : unitInterval × ℝ => expandedClock m hm q.1 q.2)
        (expandedClock_joint_continuous m hm) (continuous_id.prodMk continuous_const)
    exact Continuous.comp' (f := fun t : unitInterval => expandedClock m hm t y)
      (g := fun s : ℝ => rawPhase m hm s) (rawPhase m hm).continuous hc
  source' := actual_finite_rawPhase_collar m hm 0 y (finitePhaseCollar_endpoints m hm).1 hy
  target' := actual_finite_rawPhase_collar m hm 1 y (finitePhaseCollar_endpoints m hm).2 hy

private def rawTrimmedLoop : Path (1 : Circle) 1 where
  toFun t := rawPhase m hm (trimmedClock m hm t)
  continuous_toFun := (rawPhase m hm).continuous.comp (by unfold trimmedClock; fun_prop)
  source' := by
    simpa only [expandedClock_zero] using actual_finite_rawPhase_collar m hm 0 0
      (finitePhaseCollar_endpoints m hm).1 (zero_mem_finite_width m hm)
  target' := by
    simpa only [expandedClock_zero] using actual_finite_rawPhase_collar m hm 1 0
      (finitePhaseCollar_endpoints m hm).2 (zero_mem_finite_width m hm)

private theorem scaled_width_bound (τ : unitInterval) (y : ℝ) (hy : |y| < finiteWidthBound m hm) :
    |(1 - (τ : ℝ)) * y| < finiteWidthBound m hm := by
  have hτ0 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.property.2
  have hτ1 : 1 - (τ : ℝ) ≤ 1 := by linarith [τ.property.1]
  rw [abs_mul, abs_of_nonneg hτ0]
  exact (mul_le_of_le_one_left (abs_nonneg y) hτ1).trans_lt hy

private def finiteRawToTrimmedHomotopy (y : ℝ) (hy : |y| < finiteWidthBound m hm) :
    (actualFiniteRawLoop m hm y hy).toContinuousMap.HomotopyRel
      (rawTrimmedLoop m hm).toContinuousMap (finitePhaseCollar m hm) where
  toFun q := rawPhase m hm (expandedClock m hm q.2 ((1 - (q.1 : ℝ)) * y))
  continuous_toFun := by
    have hc : Continuous (fun q : unitInterval × unitInterval =>
        expandedClock m hm q.2 ((1 - (q.1 : ℝ)) * y)) :=
      Continuous.comp' (f := fun q : unitInterval × unitInterval =>
          (q.2, (1 - (q.1 : ℝ)) * y))
        (g := fun r : unitInterval × ℝ => expandedClock m hm r.1 r.2)
        (expandedClock_joint_continuous m hm)
        (continuous_snd.prodMk ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const))
    exact Continuous.comp' (f := fun q : unitInterval × unitInterval =>
        expandedClock m hm q.2 ((1 - (q.1 : ℝ)) * y))
      (g := fun s : ℝ => rawPhase m hm s) (rawPhase m hm).continuous hc
  map_zero_left t := by
    simp only [Set.Icc.coe_zero, sub_zero, one_mul]
    rfl
  map_one_left t := by
    simp only [Set.Icc.coe_one, sub_self, zero_mul, expandedClock_zero]
    rfl
  prop' τ t ht := by
    change rawPhase m hm (expandedClock m hm t ((1 - (τ : ℝ)) * y)) =
      rawPhase m hm (expandedClock m hm t y)
    rw [actual_finite_rawPhase_collar m hm t _ ht (scaled_width_bound m hm τ y hy),
      actual_finite_rawPhase_collar m hm t y ht hy]

private def rawTrimmedToRelativeHomotopy :
    (rawTrimmedLoop m hm).toContinuousMap.HomotopyRel
      (trimmedRelativeLoop m hm).toContinuousMap (finitePhaseCollar m hm) where
  toFun q := rawToRelativePhase m hm (q.1, trimmedClock m hm q.2)
  continuous_toFun := (rawToRelativePhase m hm).continuous.comp
    (continuous_fst.prodMk (by unfold trimmedClock; fun_prop))
  map_zero_left t := rawToRelativePhase_zero m hm _
  map_one_left t := rawToRelativePhase_one m hm _
  prop' τ t ht := by
    have hmargin := actual_finite_collar_margin m hm t 0 ht (zero_mem_finite_width m hm)
    rw [expandedClock_zero] at hmargin
    change rawToRelativePhase m hm (τ, trimmedClock m hm t) = rawPhase m hm (trimmedClock m hm t)
    rw [rawToRelativePhase_fixed m hm τ _ hmargin, rawPhase_eq_one_of_threshold_lt m hm _ hmargin]

private def relativeToCollaredHomotopy :
    (trimmedRelativeLoop m hm).toContinuousMap.HomotopyRel
      (collaredStandardLoop m hm).toContinuousMap (finitePhaseCollar m hm) where
  toHomotopy := (collaredPhaseHomotopy m hm).toHomotopy
  prop' τ _t ht := (collaredPhaseHomotopy m hm).eq_fst τ (finitePhaseCollar_subset_phaseCollar m hm ht)

/-- The exact original finite-width raw phase is joined to the collared
negative-m standard loop, relative to the SAME positive collars at every
stage.  All widths and collar bounds are supplied internally. -/
def finiteWidthCollaredHomotopy (y : ℝ) (hy : |y| < finiteWidthBound m hm) :
    (actualFiniteRawLoop m hm y hy).toContinuousMap.HomotopyRel
      (collaredStandardLoop m hm).toContinuousMap (finitePhaseCollar m hm) :=
  (finiteRawToTrimmedHomotopy m hm y hy).trans
    ((rawTrimmedToRelativeHomotopy m hm).trans (relativeToCollaredHomotopy m hm))

theorem finiteWidthCollaredHomotopy_zero (y : ℝ) (hy : |y| < finiteWidthBound m hm) (t : unitInterval) :
    finiteWidthCollaredHomotopy m hm y hy (0, t) = rawPhase m hm (expandedClock m hm t y) :=
  (finiteWidthCollaredHomotopy m hm y hy).apply_zero t

theorem finiteWidthCollaredHomotopy_one (y : ℝ) (hy : |y| < finiteWidthBound m hm) (t : unitInterval) :
    finiteWidthCollaredHomotopy m hm y hy (1, t) =
      Circle.exp (-(m : ℝ) * (2 * Real.pi) * (compressionClock m hm t : ℝ)) :=
  ((finiteWidthCollaredHomotopy m hm y hy).apply_one t).trans (collaredStandardLoop_apply m hm t)

theorem finiteWidthCollaredHomotopy_fixed (y : ℝ) (hy : |y| < finiteWidthBound m hm)
    (τ t : unitInterval) (ht : t ∈ finitePhaseCollar m hm) :
    finiteWidthCollaredHomotopy m hm y hy (τ, t) = 1 := by
  rw [(finiteWidthCollaredHomotopy m hm y hy).eq_fst τ ht]
  exact actual_finite_rawPhase_collar m hm t y ht hy

theorem finiteWidthCollaredHomotopy_ne_zero (y : ℝ) (hy : |y| < finiteWidthBound m hm)
    (q : unitInterval × unitInterval) : (finiteWidthCollaredHomotopy m hm y hy q : ℂ) ≠ 0 :=
  (finiteWidthCollaredHomotopy m hm y hy q).coe_ne_zero

def finiteWidthCollaredBasedHomotopy (y : ℝ) (hy : |y| < finiteWidthBound m hm) :
    (actualFiniteRawLoop m hm y hy).Homotopy (collaredStandardLoop m hm) where
  toHomotopy := (finiteWidthCollaredHomotopy m hm y hy).toHomotopy
  prop' τ t ht := by
    apply (finiteWidthCollaredHomotopy m hm y hy).eq_fst
    rcases ht with rfl | ht
    · exact (finitePhaseCollar_endpoints m hm).1
    · have ht1 : t = 1 := ht
      subst t
      exact (finitePhaseCollar_endpoints m hm).2

/-- At the first time, the phase is bound to the literal original inverse
band at the SAME finite y, x clock and amplitude. -/
theorem finiteWidthCollaredHomotopy_initial_band (y : ℝ) (hy : |y| < finiteWidthBound m hm)
    (t : unitInterval) :
    phaseBand m hm 1 (finiteWidthCollaredHomotopy m hm y hy (0, t)) t y =
      inverseBandCurve m hm t y := by
  rw [finiteWidthCollaredHomotopy_zero m hm y hy t]
  exact phaseBand_rawPhase_eq_inverseBandCurve m hm t y

end KnotHolonomy.ProofExecution20261018.Task0302.FiniteWidthPhaseHomotopy
