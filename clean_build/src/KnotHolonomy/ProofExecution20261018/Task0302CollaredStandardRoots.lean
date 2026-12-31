import KnotHolonomy.ProofExecution20261018.Task0302CollaredPhaseHomotopy

/-!
# The actual collared standard phase: its negative imaginary roots

The phase is the fixed target constructed in `CollaredPhaseHomotopy`.
Its original clamp clock is retained.  The condition used here is BOTH
real part zero and imaginary part negative, so there are exactly m roots,
at quarter turns of the negative m rotation.  An actual real extension of
the same clamped angle has a strictly negative derivative at every root.

These are scalar phase data.  No whole Gauss fibre, Gauss local degree,
or global H2 value is asserted or assumed in this file.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.CollaredStandardRoots

open CollaredPhaseHomotopy

variable (m : ℕ) (hm : 0 < m)

/-- The positive length of the actual compression middle. -/
def compressionSpan : ℝ := 1 - 2 * phaseCollarWidth m hm

theorem compressionSpan_pos : 0 < compressionSpan m hm := by
  unfold compressionSpan
  linarith [phaseCollarWidth_le_quarter m hm]

/-- Quarter-turn parameters before the fixed collar compression. -/
def rootFraction (k : Fin m) : ℝ := ((k.val : ℝ) + 1 / 4) / (m : ℝ)

include hm in
theorem rootFraction_mem_Ioo (k : Fin m) : rootFraction m k ∈ Ioo (0 : ℝ) 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk0 : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have hk1 : (k.val : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  constructor
  · exact div_pos (by linarith) hmR
  · exact (div_lt_one hmR).mpr (by linarith)

/-- The explicit parameters in the ORIGINAL unit time interval. -/
def standardRootParameter (k : Fin m) : ℝ :=
  phaseCollarWidth m hm + compressionSpan m hm * rootFraction m k

theorem standardRootParameter_mem_middle (k : Fin m) :
    standardRootParameter m hm k ∈
      Ioo (phaseCollarWidth m hm) (1 - phaseCollarWidth m hm) := by
  have hq := rootFraction_mem_Ioo m hm k
  have hD := compressionSpan_pos m hm
  have h0 := mul_pos hD hq.1
  have h1 := mul_lt_mul_of_pos_left hq.2 hD
  change phaseCollarWidth m hm < phaseCollarWidth m hm + compressionSpan m hm * rootFraction m k ∧
    phaseCollarWidth m hm + compressionSpan m hm * rootFraction m k < 1 - phaseCollarWidth m hm
  dsimp only [compressionSpan] at h0 h1 ⊢
  constructor <;> linarith

theorem standardRootParameter_mem_unit (k : Fin m) :
    standardRootParameter m hm k ∈ Ioo (0 : ℝ) 1 := by
  have ht := standardRootParameter_mem_middle m hm k
  have ha := phaseCollarWidth_pos m hm
  constructor <;> linarith [ht.1, ht.2]

/-- Exactly one candidate for each k in Fin m, with no chosen roots. -/
def standardRoot (k : Fin m) : unitInterval :=
  ⟨standardRootParameter m hm k, (standardRootParameter_mem_unit m hm k).1.le,
    (standardRootParameter_mem_unit m hm k).2.le⟩

theorem standardRoot_coe (k : Fin m) :
    (standardRoot m hm k : ℝ) = phaseCollarWidth m hm +
      (1 - 2 * phaseCollarWidth m hm) * (((k.val : ℝ) + 1 / 4) / (m : ℝ)) := rfl

theorem standardRoot_mem_middle (k : Fin m) :
    (standardRoot m hm k : ℝ) ∈
      Ioo (phaseCollarWidth m hm) (1 - phaseCollarWidth m hm) :=
  standardRootParameter_mem_middle m hm k

theorem compressionClock_standardRoot (k : Fin m) :
    (compressionClock m hm (standardRoot m hm k) : ℝ) = rootFraction m k := by
  have ht := standardRoot_mem_middle m hm k
  rw [compressionClock_middle m hm _ ⟨ht.1.le, ht.2.le⟩]
  change (phaseCollarWidth m hm + compressionSpan m hm * rootFraction m k -
    phaseCollarWidth m hm) / compressionSpan m hm = rootFraction m k
  field_simp [(compressionSpan_pos m hm).ne']
  ring

theorem standardRoot_injective : Function.Injective (standardRoot m hm) := by
  intro k l hkl
  have he := congrArg (fun t : unitInterval => (compressionClock m hm t : ℝ)) hkl
  rw [compressionClock_standardRoot, compressionClock_standardRoot] at he
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  dsimp only [rootFraction] at he
  have hk : (k.val : ℝ) = (l.val : ℝ) := by
    field_simp [hmR] at he
    linarith
  apply Fin.ext
  exact_mod_cast hk

/-- The affine angle on the actual open compression middle. -/
def affineAngle (t : ℝ) : ℝ :=
  -(m : ℝ) * (2 * Real.pi) * ((t - phaseCollarWidth m hm) / compressionSpan m hm)

/-- An all-real extension of the SAME original clamped angle, not a new
clock substituted into the target loop. -/
def clampedAngle (t : ℝ) : ℝ :=
  -(m : ℝ) * (2 * Real.pi) *
    max 0 (min 1 ((t - phaseCollarWidth m hm) / compressionSpan m hm))

theorem collaredStandardLoop_eq_exp_clampedAngle (t : unitInterval) :
    collaredStandardLoop m hm t = Circle.exp (clampedAngle m hm (t : ℝ)) := by
  rw [collaredStandardLoop_apply]
  rfl

theorem clampedAngle_eq_affineAngle (t : ℝ)
    (ht : t ∈ Icc (phaseCollarWidth m hm) (1 - phaseCollarWidth m hm)) :
    clampedAngle m hm t = affineAngle m hm t := by
  have h0 : 0 ≤ (t - phaseCollarWidth m hm) / compressionSpan m hm :=
    div_nonneg (sub_nonneg.mpr ht.1) (compressionSpan_pos m hm).le
  have h1 : (t - phaseCollarWidth m hm) / compressionSpan m hm ≤ 1 := by
    apply (div_le_iff₀ (compressionSpan_pos m hm)).mpr
    dsimp only [compressionSpan]
    linarith [ht.2]
  unfold clampedAngle affineAngle
  rw [min_eq_right h1, max_eq_right h0]

theorem collaredStandardLoop_middle (t : unitInterval)
    (ht : (t : ℝ) ∈ Icc (phaseCollarWidth m hm) (1 - phaseCollarWidth m hm)) :
    collaredStandardLoop m hm t = Circle.exp (affineAngle m hm (t : ℝ)) := by
  rw [collaredStandardLoop_eq_exp_clampedAngle, clampedAngle_eq_affineAngle m hm _ ht]

theorem affineAngle_standardRoot (k : Fin m) :
    affineAngle m hm (standardRoot m hm k : ℝ) =
      -(Real.pi / 2) - (k.val : ℝ) * (2 * Real.pi) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  change -(m : ℝ) * (2 * Real.pi) *
    ((phaseCollarWidth m hm + compressionSpan m hm * rootFraction m k -
      phaseCollarWidth m hm) / compressionSpan m hm) = _
  dsimp only [rootFraction]
  field_simp [(compressionSpan_pos m hm).ne', hmR]
  ring

theorem clampedAngle_standardRoot (k : Fin m) :
    clampedAngle m hm (standardRoot m hm k : ℝ) =
      -(Real.pi / 2) - (k.val : ℝ) * (2 * Real.pi) := by
  have ht := standardRoot_mem_middle m hm k
  rw [clampedAngle_eq_affineAngle m hm _ ⟨ht.1.le, ht.2.le⟩,
    affineAngle_standardRoot]

theorem standardRoot_cos_sin (k : Fin m) :
    Real.cos (clampedAngle m hm (standardRoot m hm k : ℝ)) = 0 ∧
    Real.sin (clampedAngle m hm (standardRoot m hm k : ℝ)) = -1 := by
  rw [clampedAngle_standardRoot]
  have hc := Real.cos_sub_int_mul_two_pi (-(Real.pi / 2)) (k.val : ℤ)
  have hs := Real.sin_sub_int_mul_two_pi (-(Real.pi / 2)) (k.val : ℤ)
  norm_cast at hc hs
  simpa only [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two] using
    And.intro hc hs

theorem collaredStandardLoop_re_im (t : unitInterval) :
    ((collaredStandardLoop m hm t : Circle) : ℂ).re =
      Real.cos (clampedAngle m hm (t : ℝ)) ∧
    ((collaredStandardLoop m hm t : Circle) : ℂ).im =
      Real.sin (clampedAngle m hm (t : ℝ)) := by
  rw [collaredStandardLoop_eq_exp_clampedAngle]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    and_self]

theorem standardRoot_re_im (k : Fin m) :
    ((collaredStandardLoop m hm (standardRoot m hm k) : Circle) : ℂ).re = 0 ∧
    ((collaredStandardLoop m hm (standardRoot m hm k) : Circle) : ℂ).im = -1 := by
  rw [(collaredStandardLoop_re_im m hm _).1, (collaredStandardLoop_re_im m hm _).2]
  exact standardRoot_cos_sin m hm k

/-- The actual clamped angle agrees with the affine angle on a real
neighborhood of every root.  This is the required clamp germ binding. -/
theorem clampedAngle_eventuallyEq_affineAngle (k : Fin m) :
    clampedAngle m hm =ᶠ[𝓝 (standardRoot m hm k : ℝ)] affineAngle m hm := by
  filter_upwards [isOpen_Ioo.mem_nhds (standardRoot_mem_middle m hm k)] with t ht
  exact clampedAngle_eq_affineAngle m hm t ⟨ht.1.le, ht.2.le⟩

theorem affineAngle_hasDerivAt (t : ℝ) :
    HasDerivAt (affineAngle m hm)
      (-(m : ℝ) * (2 * Real.pi) / compressionSpan m hm) t := by
  convert (((hasDerivAt_id t).sub_const (phaseCollarWidth m hm)).div_const
    (compressionSpan m hm)).const_mul (-(m : ℝ) * (2 * Real.pi)) using 1
  · rfl
  · ring

theorem clampedAngle_hasDerivAt_standardRoot (k : Fin m) :
    HasDerivAt (clampedAngle m hm)
      (-(m : ℝ) * (2 * Real.pi) / compressionSpan m hm)
      (standardRoot m hm k : ℝ) :=
  (affineAngle_hasDerivAt m hm _).congr_of_eventuallyEq
    (clampedAngle_eventuallyEq_affineAngle m hm k)

theorem clampedAngle_deriv_standardRoot (k : Fin m) :
    deriv (clampedAngle m hm) (standardRoot m hm k : ℝ) =
      -(m : ℝ) * (2 * Real.pi) / (1 - 2 * phaseCollarWidth m hm) :=
  (clampedAngle_hasDerivAt_standardRoot m hm k).deriv

theorem standardAngleSlope_neg :
    -(m : ℝ) * (2 * Real.pi) / (1 - 2 * phaseCollarWidth m hm) < 0 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hmR)
    (mul_pos (by norm_num) Real.pi_pos)) (compressionSpan_pos m hm)

theorem clampedAngle_deriv_standardRoot_neg (k : Fin m) :
    deriv (clampedAngle m hm) (standardRoot m hm k : ℝ) < 0 := by
  rw [clampedAngle_deriv_standardRoot]
  exact standardAngleSlope_neg m hm

private theorem root_of_sin_eq_neg_one (t : unitInterval)
    (hs : Real.sin (clampedAngle m hm (t : ℝ)) = -1) :
    ∃ k : Fin m, t = standardRoot m hm k := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let r : ℝ := (compressionClock m hm t : ℝ)
  have hr0 : 0 ≤ r := (compressionClock m hm t).property.1
  have hr1 : r ≤ 1 := (compressionClock m hm t).property.2
  obtain ⟨n, hn⟩ := Real.sin_eq_neg_one_iff.mp hs
  change -(Real.pi / 2) + (n : ℝ) * (2 * Real.pi) =
    -(m : ℝ) * (2 * Real.pi) * r at hn
  have hperiod : (n : ℝ) + (m : ℝ) * r = 1 / 4 := by
    apply mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
    nlinarith [hn]
  have hnR : (n : ℝ) < 1 := by
    nlinarith [mul_nonneg hmR.le hr0]
  have hnZ : n < 1 := by exact_mod_cast hnR
  have hn0 : n ≤ 0 := by omega
  have hnmR : -(m : ℝ) < (n : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left hr1 hmR.le
    nlinarith
  have hnm : -(m : ℤ) < n := by exact_mod_cast hnmR
  have hkcast : (((-n).toNat : ℕ) : ℤ) = -n :=
    Int.toNat_of_nonneg (neg_nonneg.mpr hn0)
  let k : Fin m := ⟨(-n).toNat, by omega⟩
  have hkr : (k.val : ℝ) = -(n : ℝ) := by
    change (((-n).toNat : ℕ) : ℝ) = -(n : ℝ)
    exact_mod_cast hkcast
  have hr : r = rootFraction m k := by
    change r = ((k.val : ℝ) + 1 / 4) / (m : ℝ)
    apply (eq_div_iff hmR.ne').mpr
    nlinarith [hkr]
  have hrmid : r ∈ Ioo (0 : ℝ) 1 := by
    rw [hr]
    exact rootFraction_mem_Ioo m hm k
  have ht0 : phaseCollarWidth m hm < (t : ℝ) := by
    by_contra ht
    have he := compressionClock_first m hm t (not_lt.mp ht)
    have hzero : r = 0 := congrArg (fun u : unitInterval => (u : ℝ)) he
    linarith [hrmid.1]
  have ht1 : (t : ℝ) < 1 - phaseCollarWidth m hm := by
    by_contra ht
    have he := compressionClock_last m hm t (not_lt.mp ht)
    have hone : r = 1 := congrArg (fun u : unitInterval => (u : ℝ)) he
    linarith [hrmid.2]
  have hclock := compressionClock_middle m hm t ⟨ht0.le, ht1.le⟩
  change r = ((t : ℝ) - phaseCollarWidth m hm) / compressionSpan m hm at hclock
  have htime : (t : ℝ) - phaseCollarWidth m hm =
      r * compressionSpan m hm := (div_eq_iff (compressionSpan_pos m hm).ne').mp hclock.symm
  refine ⟨k, ?_⟩
  apply Subtype.ext
  change (t : ℝ) = phaseCollarWidth m hm + compressionSpan m hm * rootFraction m k
  rw [← hr]
  linarith

/-- Exact classification of the relevant phase pole condition.  Requiring
negative imaginary part selects m roots, not the 2m cosine roots. -/
theorem collaredStandardLoop_negative_imaginary_roots (t : unitInterval) :
    (((collaredStandardLoop m hm t : Circle) : ℂ).re = 0 ∧
      ((collaredStandardLoop m hm t : Circle) : ℂ).im < 0) ↔
      ∃ k : Fin m, t = standardRoot m hm k := by
  constructor
  · rintro ⟨hc, hs⟩
    rw [(collaredStandardLoop_re_im m hm t).1] at hc
    rw [(collaredStandardLoop_re_im m hm t).2] at hs
    have hsq : Real.sin (clampedAngle m hm (t : ℝ)) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (clampedAngle m hm (t : ℝ))]
    have hsin : Real.sin (clampedAngle m hm (t : ℝ)) = -1 := by
      rcases sq_eq_one_iff.mp hsq with he | he
      · linarith
      · exact he
    exact root_of_sin_eq_neg_one m hm t hsin
  · rintro ⟨k, rfl⟩
    have hr := standardRoot_re_im m hm k
    exact ⟨hr.1, by rw [hr.2]; norm_num⟩

theorem collaredStandardLoop_negative_imaginary_fibre :
    {t : unitInterval | ((collaredStandardLoop m hm t : Circle) : ℂ).re = 0 ∧
      ((collaredStandardLoop m hm t : Circle) : ℂ).im < 0} =
      Set.range (standardRoot m hm) := by
  ext t
  constructor
  · intro ht
    obtain ⟨k, hk⟩ := (collaredStandardLoop_negative_imaginary_roots m hm t).mp ht
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact (collaredStandardLoop_negative_imaginary_roots m hm _).mpr ⟨k, rfl⟩

end KnotHolonomy.ProofExecution20261018.Task0302.CollaredStandardRoots
