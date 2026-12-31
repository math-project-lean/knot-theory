import KnotHolonomy.ProofExecution20261018.Task0302CollaredStandardRoots
import KnotHolonomy.ProofExecution20261018.Task0302PhaseBandSeparation

/-!
# Actual finite-width standard band/core root pairs

The actual expanded clock at the previously classified scalar phase roots
stays inside the original zero-width core clock interval at one internally
supplied common small width.  This constructs the second core parameter,
its exact clock binding and uniqueness.  At positive physical width the
actual SECOND-minus-FIRST band/core difference points north exactly at
these m pairs.  The amplitude remains the original finite-width amplitude.

Only the band/core pieces are treated here.  No whole closed Gauss fibre,
connector exclusion, local Gauss degree, or final H2 value is asserted.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualStandardBandRoots

open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine
open ActualPhaseWinding ActualBandTransverseFrame CollaredPhaseHomotopy
open CollaredStandardRoots UniformPhaseBowlAvoidance PhaseBandSeparation
open ActualBandParallelStrip

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

theorem trimmedClock_injective : Function.Injective (trimmedClock m hm) := by
  intro t v h
  change firstWidthClock m hm zeroWidth + coreClockSpeed m hm * (t : ℝ) =
    firstWidthClock m hm zeroWidth + coreClockSpeed m hm * (v : ℝ) at h
  exact Subtype.ext (mul_left_cancel₀ (coreClockSpeed_pos m hm).ne' (add_left_cancel h))

theorem trimmedClock_mem_open (t : unitInterval) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    trimmedClock m hm t ∈
      Ioo (firstWidthClock m hm zeroWidth) (lastWidthClock m hm zeroWidth) := by
  have h0 := mul_pos (coreClockSpeed_pos m hm) ht.1
  have h1 := mul_lt_mul_of_pos_left ht.2 (coreClockSpeed_pos m hm)
  change firstWidthClock m hm zeroWidth <
      firstWidthClock m hm zeroWidth + coreClockSpeed m hm * (t : ℝ) ∧
    firstWidthClock m hm zeroWidth + coreClockSpeed m hm * (t : ℝ) <
      lastWidthClock m hm zeroWidth
  dsimp only [coreClockSpeed] at h0 h1 ⊢
  constructor <;> linarith

/-- One common positive width for all actual Fin m scalar roots.  Only
the original expanded-clock continuity and the actual root locations enter. -/
theorem exists_uniform_root_clock_width :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : Fin m) (y : ℝ), |y| < δ →
      expandedClock m hm (standardRoot m hm k) y ∈
        Ioo (firstWidthClock m hm zeroWidth) (lastWidthClock m hm zeroWidth) := by
  let U : Set ℝ := ⋂ k : Fin m, (expandedClock m hm (standardRoot m hm k)) ⁻¹'
    Ioo (firstWidthClock m hm zeroWidth) (lastWidthClock m hm zeroWidth)
  have hU : IsOpen U := isOpen_iInter_of_finite (fun k =>
    isOpen_Ioo.preimage (expandedClock m hm (standardRoot m hm k)).continuous)
  have hzero : (0 : ℝ) ∈ U := by
    simp only [U, mem_iInter, mem_preimage]
    intro k
    rw [expandedClock_zero]
    exact trimmedClock_mem_open m hm _ (standardRootParameter_mem_unit m hm k)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 hzero
  refine ⟨δ, hδ, ?_⟩
  intro k y hy
  have hmem : y ∈ U := hball (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy)
  exact (mem_iInter.mp hmem) k

/-- The internally chosen extra width bound accepted by the actual
`PhaseComparisonData.chosenWidth` selection. -/
def rootWidthBound : ℝ := Classical.choose (exists_uniform_root_clock_width m hm)

theorem rootWidthBound_pos : 0 < rootWidthBound m hm :=
  (Classical.choose_spec (exists_uniform_root_clock_width m hm)).1

theorem expandedClock_standardRoot_mem (k : Fin m) (y : ℝ)
    (hy : |y| < rootWidthBound m hm) :
    expandedClock m hm (standardRoot m hm k) y ∈
      Ioo (firstWidthClock m hm zeroWidth) (lastWidthClock m hm zeroWidth) :=
  (Classical.choose_spec (exists_uniform_root_clock_width m hm)).2 k y hy

/-- The actual second core time, defined from its exact finite-width x clock. -/
def secondRootParameter (k : Fin m) (y : ℝ) : ℝ :=
  (expandedClock m hm (standardRoot m hm k) y - firstWidthClock m hm zeroWidth) /
    coreClockSpeed m hm

theorem secondRootParameter_continuous (k : Fin m) :
    Continuous (secondRootParameter m hm k) :=
  ((expandedClock m hm (standardRoot m hm k)).continuous.sub continuous_const).div_const _

theorem secondRootParameter_mem_unit (k : Fin m) (y : ℝ)
    (hy : |y| < rootWidthBound m hm) :
    secondRootParameter m hm k y ∈ Ioo (0 : ℝ) 1 := by
  have hc := expandedClock_standardRoot_mem m hm k y hy
  constructor
  · exact div_pos (sub_pos.mpr hc.1) (coreClockSpeed_pos m hm)
  · apply (div_lt_one (coreClockSpeed_pos m hm)).mpr
    dsimp only [coreClockSpeed]
    linarith [hc.2]

/-- A genuine point of the original unit core interval, strictly interior. -/
def secondRoot (k : Fin m) (y : ℝ) (hy : |y| < rootWidthBound m hm) : unitInterval :=
  ⟨secondRootParameter m hm k y, (secondRootParameter_mem_unit m hm k y hy).1.le,
    (secondRootParameter_mem_unit m hm k y hy).2.le⟩

theorem secondRoot_coe (k : Fin m) (y : ℝ) (hy : |y| < rootWidthBound m hm) :
    (secondRoot m hm k y hy : ℝ) =
      (expandedClock m hm (standardRoot m hm k) y - firstWidthClock m hm zeroWidth) /
        coreClockSpeed m hm := rfl

theorem secondRoot_mem_open (k : Fin m) (y : ℝ) (hy : |y| < rootWidthBound m hm) :
    (secondRoot m hm k y hy : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  secondRootParameter_mem_unit m hm k y hy

theorem trimmedClock_secondRoot (k : Fin m) (y : ℝ)
    (hy : |y| < rootWidthBound m hm) :
    trimmedClock m hm (secondRoot m hm k y hy) =
      expandedClock m hm (standardRoot m hm k) y := by
  change firstWidthClock m hm zeroWidth + coreClockSpeed m hm *
    ((expandedClock m hm (standardRoot m hm k) y - firstWidthClock m hm zeroWidth) /
      coreClockSpeed m hm) = _
  field_simp [(coreClockSpeed_pos m hm).ne']
  ring

theorem secondRoot_unique (k : Fin m) (y : ℝ) (hy : |y| < rootWidthBound m hm)
    (v : unitInterval)
    (hv : trimmedClock m hm v = expandedClock m hm (standardRoot m hm k) y) :
    v = secondRoot m hm k y hy :=
  trimmedClock_injective m hm (hv.trans (trimmedClock_secondRoot m hm k y hy).symm)

theorem secondRoot_zero (k : Fin m) :
    secondRoot m hm k 0 (by simpa only [abs_zero] using rootWidthBound_pos m hm) =
      standardRoot m hm k := by
  apply trimmedClock_injective m hm
  rw [trimmedClock_secondRoot, expandedClock_zero]

/-- The ordered pair is FIRST band time, SECOND core time throughout. -/
def bandCoreRoot (y : ℝ) (hy : |y| < rootWidthBound m hm) (k : Fin m) :
    unitInterval × unitInterval :=
  (standardRoot m hm k, secondRoot m hm k y hy)

theorem bandCoreRoot_injective (y : ℝ) (hy : |y| < rootWidthBound m hm) :
    Function.Injective (bandCoreRoot m hm y hy) := by
  intro k l h
  exact standardRoot_injective m hm (congrArg Prod.fst h)

theorem bandCoreRoot_mem_open (y : ℝ) (hy : |y| < rootWidthBound m hm) (k : Fin m) :
    ((bandCoreRoot m hm y hy k).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
    ((bandCoreRoot m hm y hy k).2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨standardRootParameter_mem_unit m hm k, secondRoot_mem_open m hm k y hy⟩

/-- Literal SECOND-minus-FIRST, using phaseBand at graph height zero and
the SAME actual finite width.  The second point is the width-zero core. -/
def bandCoreDifference (t v : unitInterval) (y : ℝ) : R3 :=
  phaseBand m hm 0 1 v 0 - phaseBand m hm 0 (collaredStandardLoop m hm t) t y

theorem bandCoreDifference_formula (t v : unitInterval) (y : ℝ) :
    bandCoreDifference m hm t v y =
      ![trimmedClock m hm v - expandedClock m hm t y,
        -(phaseAmplitude m hm t y * ((collaredStandardLoop m hm t : Circle) : ℂ).re),
        -(phaseAmplitude m hm t y * ((collaredStandardLoop m hm t : Circle) : ℂ).im)] := by
  ext i
  fin_cases i
  · change (_ + expandedClock m hm v 0) - (_ + expandedClock m hm t y) =
      trimmedClock m hm v - expandedClock m hm t y
    rw [expandedClock_zero]
    ring
  · change (_ + phaseAmplitude m hm v 0 * ((1 : Circle) : ℂ).re) -
      (_ + phaseAmplitude m hm t y * ((collaredStandardLoop m hm t : Circle) : ℂ).re) =
        -(phaseAmplitude m hm t y * ((collaredStandardLoop m hm t : Circle) : ℂ).re)
    rw [phaseAmplitude_zero]
    ring
  · change (0 * _ + phaseAmplitude m hm v 0 * ((1 : Circle) : ℂ).im) -
      (0 * _ + phaseAmplitude m hm t y * ((collaredStandardLoop m hm t : Circle) : ℂ).im) =
        -(phaseAmplitude m hm t y * ((collaredStandardLoop m hm t : Circle) : ℂ).im)
    rw [phaseAmplitude_zero]
    ring

theorem bandCoreDifference_at_root (k : Fin m) (y : ℝ)
    (hy : |y| < rootWidthBound m hm) :
    bandCoreDifference m hm (standardRoot m hm k) (secondRoot m hm k y hy) y =
      ![0, 0, phaseAmplitude m hm (standardRoot m hm k) y] := by
  rw [bandCoreDifference_formula, trimmedClock_secondRoot,
    (standardRoot_re_im m hm k).1, (standardRoot_re_im m hm k).2]
  simp only [sub_self, mul_zero, neg_zero, mul_neg_one, neg_neg]

/-- The actual band/core positive-z condition, with finite-width amplitude
and the original clock, holds at precisely the explicitly constructed m pairs. -/
theorem bandCoreDifference_north_iff (y : PhysicalWidth m hm)
    (hy0 : 0 < (y : ℝ)) (hy : |(y : ℝ)| < rootWidthBound m hm)
    (t v : unitInterval) :
    (bandCoreDifference m hm t v (y : ℝ) 0 = 0 ∧
      bandCoreDifference m hm t v (y : ℝ) 1 = 0 ∧
      0 < bandCoreDifference m hm t v (y : ℝ) 2) ↔
      ∃ k : Fin m, (t, v) = bandCoreRoot m hm (y : ℝ) hy k := by
  constructor
  · rintro ⟨hx, hr, hi⟩
    rw [bandCoreDifference_formula] at hx hr hi
    change trimmedClock m hm v - expandedClock m hm t (y : ℝ) = 0 at hx
    change -(phaseAmplitude m hm t (y : ℝ) *
      ((collaredStandardLoop m hm t : Circle) : ℂ).re) = 0 at hr
    change 0 < -(phaseAmplitude m hm t (y : ℝ) *
      ((collaredStandardLoop m hm t : Circle) : ℂ).im) at hi
    have hA := phaseAmplitude_pos m hm t y hy0
    have hre : ((collaredStandardLoop m hm t : Circle) : ℂ).re = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp hr)).resolve_left hA.ne'
    have him : ((collaredStandardLoop m hm t : Circle) : ℂ).im < 0 := by
      by_contra h
      have hp := mul_nonneg hA.le (not_lt.mp h)
      linarith
    obtain ⟨k, rfl⟩ := (collaredStandardLoop_negative_imaginary_roots m hm t).mp ⟨hre, him⟩
    have hv := secondRoot_unique m hm k (y : ℝ) hy v (sub_eq_zero.mp hx)
    subst v
    exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩
    have ht : t = standardRoot m hm k := congrArg Prod.fst hk
    have hv : v = secondRoot m hm k (y : ℝ) hy := congrArg Prod.snd hk
    subst t
    subst v
    rw [bandCoreDifference_at_root]
    exact ⟨rfl, rfl, phaseAmplitude_pos m hm _ y hy0⟩

/-- Literal y/z coordinate ratio of the actual finite-width difference.
The exact amplitude cancellation needs positivity, not an amplitude derivative. -/
theorem bandCoreDifference_yz_ratio (t v : unitInterval) (y : PhysicalWidth m hm)
    (hy0 : 0 < (y : ℝ)) :
    bandCoreDifference m hm t v (y : ℝ) 1 / bandCoreDifference m hm t v (y : ℝ) 2 =
      Real.cos (clampedAngle m hm (t : ℝ)) / Real.sin (clampedAngle m hm (t : ℝ)) := by
  rw [bandCoreDifference_formula]
  change (-(phaseAmplitude m hm t (y : ℝ) *
    ((collaredStandardLoop m hm t : Circle) : ℂ).re)) /
    (-(phaseAmplitude m hm t (y : ℝ) *
      ((collaredStandardLoop m hm t : Circle) : ℂ).im)) = _
  rw [(collaredStandardLoop_re_im m hm t).1, (collaredStandardLoop_re_im m hm t).2,
    neg_div_neg_eq]
  have hA := (phaseAmplitude_pos m hm t y hy0).ne'
  calc
    _ = (phaseAmplitude m hm t (y : ℝ) * (phaseAmplitude m hm t (y : ℝ))⁻¹) *
        (Real.cos (clampedAngle m hm (t : ℝ)) / Real.sin (clampedAngle m hm (t : ℝ))) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by rw [mul_inv_cancel₀ hA, one_mul]

/-- Real extension of the actual north y/z ratio.  The preceding theorem
binds it to the finite-width geometric ratio at every original unit time. -/
def northYRatioExtension (t : ℝ) : ℝ :=
  Real.cos (clampedAngle m hm t) / Real.sin (clampedAngle m hm t)

def northYTimeSlope : ℝ := (m : ℝ) * (2 * Real.pi) / compressionSpan m hm

theorem northYTimeSlope_pos : 0 < northYTimeSlope m hm := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  exact div_pos (mul_pos hmR (mul_pos (by norm_num) Real.pi_pos)) (compressionSpan_pos m hm)

theorem northYRatioExtension_hasDerivAt_standardRoot (k : Fin m) :
    HasDerivAt (northYRatioExtension m hm) (northYTimeSlope m hm)
      (standardRoot m hm k : ℝ) := by
  have hθ := clampedAngle_hasDerivAt_standardRoot m hm k
  have hr := standardRoot_cos_sin m hm k
  have hd := hθ.cos.div hθ.sin (by rw [hr.2]; norm_num)
  unfold northYRatioExtension
  convert hd using 1
  rw [hr.1, hr.2]
  unfold northYTimeSlope
  ring

theorem northYRatioExtension_deriv_standardRoot (k : Fin m) :
    deriv (northYRatioExtension m hm) (standardRoot m hm k : ℝ) =
      (m : ℝ) * (2 * Real.pi) / (1 - 2 * phaseCollarWidth m hm) :=
  (northYRatioExtension_hasDerivAt_standardRoot m hm k).deriv

theorem northYRatioExtension_deriv_standardRoot_pos (k : Fin m) :
    0 < deriv (northYRatioExtension m hm) (standardRoot m hm k : ℝ) := by
  rw [(northYRatioExtension_hasDerivAt_standardRoot m hm k).deriv]
  exact northYTimeSlope_pos m hm

/-- Real extension in the SECOND time of the actual x/z coordinate ratio.
Its FIRST time and its original finite width remain fixed. -/
def northXRatioExtension (t : unitInterval) (y v : ℝ) : ℝ :=
  (firstWidthClock m hm zeroWidth + coreClockSpeed m hm * v - expandedClock m hm t y) /
    (-(phaseAmplitude m hm t y * Real.sin (clampedAngle m hm (t : ℝ))))

theorem bandCoreDifference_xz_ratio (t v : unitInterval) (y : ℝ) :
    bandCoreDifference m hm t v y 0 / bandCoreDifference m hm t v y 2 =
      northXRatioExtension m hm t y (v : ℝ) := by
  rw [bandCoreDifference_formula]
  change (trimmedClock m hm v - expandedClock m hm t y) /
    (-(phaseAmplitude m hm t y * ((collaredStandardLoop m hm t : Circle) : ℂ).im)) = _
  rw [(collaredStandardLoop_re_im m hm t).2]
  rfl

theorem northXRatioExtension_hasDerivAt (t : unitInterval) (y v : ℝ) :
    HasDerivAt (northXRatioExtension m hm t y)
      (coreClockSpeed m hm /
        (-(phaseAmplitude m hm t y * Real.sin (clampedAngle m hm (t : ℝ)))) ) v := by
  convert ((((hasDerivAt_id v).const_mul (coreClockSpeed m hm)).const_add
    (firstWidthClock m hm zeroWidth)).sub_const (expandedClock m hm t y)).div_const
      (-(phaseAmplitude m hm t y * Real.sin (clampedAngle m hm (t : ℝ)))) using 1
  · rfl
  · ring

theorem northXRatioExtension_hasDerivAt_secondRoot (k : Fin m) (y : ℝ)
    (hy : |y| < rootWidthBound m hm) :
    HasDerivAt (northXRatioExtension m hm (standardRoot m hm k) y)
      (coreClockSpeed m hm / phaseAmplitude m hm (standardRoot m hm k) y)
      (secondRoot m hm k y hy : ℝ) := by
  have h := northXRatioExtension_hasDerivAt m hm (standardRoot m hm k) y
    (secondRoot m hm k y hy : ℝ)
  rw [(standardRoot_cos_sin m hm k).2] at h
  simpa only [mul_neg_one, neg_neg] using h

theorem northXRatioExtension_deriv_secondRoot_pos (k : Fin m)
    (y : PhysicalWidth m hm) (hy0 : 0 < (y : ℝ))
    (hy : |(y : ℝ)| < rootWidthBound m hm) :
    0 < deriv (northXRatioExtension m hm (standardRoot m hm k) (y : ℝ))
      (secondRoot m hm k (y : ℝ) hy : ℝ) := by
  rw [(northXRatioExtension_hasDerivAt_secondRoot m hm k (y : ℝ) hy).deriv]
  exact div_pos (coreClockSpeed_pos m hm) (phaseAmplitude_pos m hm _ y hy0)

end KnotHolonomy.ProofExecution20261018.Task0302.ActualStandardBandRoots
