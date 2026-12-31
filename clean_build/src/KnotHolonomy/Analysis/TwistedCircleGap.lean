import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# A uniform twisted Fourier gap

This file proves the genuine sequence-space spectral gap for the symbol
`i * (n + α)`, and transports it through Mathlib's Fourier Hilbert basis to
an unbounded multiplier on the circle's actual L² space. The multiplier
has its natural square-summability domain; no gap is assumed as a field.

This unit does not assert singular-cylinder Fredholmness or a gauge-theory
index comparison.
-/

noncomputable section

open scoped lp
open MeasureTheory

namespace KnotHolonomy.Analysis.TwistedCircleGap

/-- A positive lower gap for a holonomy interval contained in `(0, 1)`. -/
def intervalGap (a b : ℝ) : ℝ := min a (1 - b)

theorem intervalGap_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    0 < intervalGap a b := by
  exact lt_min ha (by linarith)

/-- Every integer angular frequency stays uniformly away from zero. -/
theorem intervalGap_le_abs_frequency {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b) (n : ℤ) :
    intervalGap a b ≤ |(n : ℝ) + α| := by
  by_cases hn : 0 ≤ n
  · have hnR : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    have hnonneg : 0 ≤ (n : ℝ) + α := by linarith [hα.1]
    rw [abs_of_nonneg hnonneg]
    exact (min_le_left _ _).trans (by linarith [hα.1])
  · have hn' : n ≤ -1 := by omega
    have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    have hnonpos : (n : ℝ) + α ≤ 0 := by linarith [hα.2]
    rw [abs_of_nonpos hnonpos]
    exact (min_le_right _ _).trans (by linarith [hα.2])

/-- Fourier symbol of the twisted angular derivative on a circle of period `2π`. -/
def twistedSymbol (α : ℝ) (n : ℤ) : ℂ :=
  Complex.I * (((n : ℝ) + α : ℝ) : ℂ)

@[simp] theorem norm_twistedSymbol (α : ℝ) (n : ℤ) :
    ‖twistedSymbol α n‖ = |(n : ℝ) + α| := by
  rw [twistedSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The natural domain of the unbounded multiplier in Mathlib's actual ℓ² space. -/
def MultiplierDomain (α : ℝ) :=
  {c : ℓ²(ℤ, ℂ) // Memℓp (fun n => twistedSymbol α n * c n) 2}

/-- Multiplication by the twisted angular symbol, on its square-summability domain. -/
def twistedMultiplier (α : ℝ) (c : MultiplierDomain α) : ℓ²(ℤ, ℂ) :=
  ⟨fun n => twistedSymbol α n * c.val n, c.property⟩

@[simp] theorem twistedMultiplier_apply (α : ℝ) (c : MultiplierDomain α) (n : ℤ) :
    twistedMultiplier α c n = twistedSymbol α n * c.val n := rfl

/-- The uniform lower norm bound is proved from the individual frequencies. -/
theorem twistedMultiplier_lower_bound {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (c : MultiplierDomain α) :
    intervalGap a b * ‖c.val‖ ≤ ‖twistedMultiplier α c‖ := by
  have hgap := intervalGap_pos ha hb
  have hpoint : ∀ n : ℤ,
      ‖(intervalGap a b • c.val : ℓ²(ℤ, ℂ)) n‖ ≤ ‖twistedMultiplier α c n‖ := by
    intro n
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hgap, twistedMultiplier_apply, norm_mul, norm_twistedSymbol]
    exact mul_le_mul_of_nonneg_right
      (intervalGap_le_abs_frequency ha hb hα n) (norm_nonneg _)
  have hnorm := lp.norm_mono (p := 2) (by norm_num) hpoint
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hgap] using hnorm

section Circle

variable (T : ℝ) [Fact (0 < T)]

/-- Actual L² functions on the additive circle, with normalized Haar measure. -/
abbrev CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := T))

/-- The natural domain obtained through Mathlib's Fourier isometry. -/
def CircleMultiplierDomain (α : ℝ) :=
  {f : CircleL2 T // Memℓp
    (fun n => twistedSymbol α n * fourierBasis.repr f n) 2}

/-- The circle multiplier is the Fourier-conjugate of the actual ℓ² multiplier. -/
def circleTwistedMultiplier (α : ℝ) (f : CircleMultiplierDomain T α) : CircleL2 T :=
  fourierBasis.repr.symm
    (twistedMultiplier α ⟨fourierBasis.repr f.val, f.property⟩)

/-- Transporting the proved gap across the Fourier isometry gives an L² theorem. -/
theorem circleTwistedMultiplier_lower_bound {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (f : CircleMultiplierDomain T α) :
    intervalGap a b * ‖f.val‖ ≤ ‖circleTwistedMultiplier T α f‖ := by
  have h := twistedMultiplier_lower_bound ha hb hα
    (⟨fourierBasis.repr f.val, f.property⟩ : MultiplierDomain α)
  simpa only [circleTwistedMultiplier, LinearIsometryEquiv.norm_map] using h

/-- An explicit Fourier-coefficient identity implies the proved L² multiplier bound. -/
theorem circleL2_lower_bound_of_coeff {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (f g : CircleL2 T)
    (hcoeff : ∀ n : ℤ, fourierCoeff g n = twistedSymbol α n * fourierCoeff f n) :
    intervalGap a b * ‖f‖ ≤ ‖g‖ := by
  have hfun : (fun n => twistedSymbol α n * fourierBasis.repr f n) =
      (fourierBasis.repr g : ℤ → ℂ) := by
    funext n
    simpa only [fourierBasis_repr] using (hcoeff n).symm
  let c : MultiplierDomain α :=
    ⟨fourierBasis.repr f, by rw [hfun]; exact lp.memℓp _⟩
  have hmult : twistedMultiplier α c = fourierBasis.repr g := by
    apply lp.ext
    exact hfun
  have h := twistedMultiplier_lower_bound ha hb hα c
  rw [hmult] at h
  simpa only [c, LinearIsometryEquiv.norm_map] using h

/-- Fourier coefficients on one period equal the coefficients of a continuous circle map. -/
theorem fourierCoeffOn_circle (f : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierCoeffOn (Fact.out : 0 < T) (fun x : ℝ => f (x : AddCircle T)) n =
      fourierCoeff f n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral f n 0]
  simp only [sub_zero, zero_add, fourier_coe_apply]

/-- The actual derivative/Fourier bridge, including the zero frequency.

The hypothesis is the real derivative of the circle map's periodic lift;
it does not assume any relation between its Fourier coefficients. -/
theorem fourierCoeff_circle_derivative (f df : C(AddCircle T, ℂ))
    (hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle T))
      (df (x : AddCircle T)) x) (n : ℤ) :
    fourierCoeff df n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (T : ℂ)) * fourierCoeff f n := by
  have hint : IntervalIntegrable (fun x : ℝ => df (x : AddCircle T)) volume 0 T :=
    (df.continuous.comp (AddCircle.continuous_mk' T)).intervalIntegrable 0 T
  have hperiod : f (T : AddCircle T) = f (0 : AddCircle T) := by
    rw [AddCircle.coe_period]
  by_cases hn : n = 0
  · subst n
    have hzero : (∫ x in 0..T, df (x : AddCircle T)) = 0 := by
      simpa [hperiod] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hderiv x) hint)
    rw [fourierCoeff_eq_intervalIntegral df 0 0]
    simp [hzero]
  · have hcoeff := fourierCoeffOn_of_hasDerivAt (Fact.out : 0 < T) hn
      (fun x _ => hderiv x) hint
    rw [fourierCoeffOn_circle T f n, fourierCoeffOn_circle T df n] at hcoeff
    simp [hperiod] at hcoeff
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
    field_simp [hnC, hpiC, Complex.I_ne_zero] at hcoeff
    have hcoeffI := congrArg (fun z : ℂ => Complex.I * z) hcoeff
    ring_nf at hcoeffI
    simp only [Complex.I_sq] at hcoeffI
    field_simp [hTC]
    linear_combination -hcoeffI
/-- A continuous circle map as an actual L² equivalence class. -/
def toCircleL2 (f : C(AddCircle T, ℂ)) : CircleL2 T :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f

@[simp] theorem fourierCoeff_toCircleL2 (f : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierCoeff (toCircleL2 T f) n = fourierCoeff f n :=
  fourierCoeff_toLp f n

/-- The normalized angular derivative plus the constant holonomy term.

For period `T`, angular frequency `n` has derivative `2π i n / T`.
The normalization `T / (2π)` gives exactly the symbol `i * (n + α)`.
For `T = 2π`, this is the usual derivative `df + i α f`. -/
def normalizedTwistedDerivative (α : ℝ) (f df : C(AddCircle T, ℂ)) :
    C(AddCircle T, ℂ) :=
  ((T : ℂ) / (2 * (Real.pi : ℂ))) • df + (Complex.I * (α : ℂ)) • f

/-- The actual normalized twisted derivative has the proved multiplier's Fourier symbol. -/
theorem fourierCoeff_normalizedTwistedDerivative (α : ℝ)
    (f df : C(AddCircle T, ℂ))
    (hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle T))
      (df (x : AddCircle T)) x) (n : ℤ) :
    fourierCoeff (normalizedTwistedDerivative T α f df) n =
      twistedSymbol α n * fourierCoeff f n := by
  have hdf : Integrable
      (((T : ℂ) / (2 * (Real.pi : ℂ))) • (df : AddCircle T → ℂ))
      AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp
      (ContinuousMap.memLp (p := 1) AddCircle.haarAddCircle ℂ
        (((T : ℂ) / (2 * (Real.pi : ℂ))) • df))
  have hf : Integrable
      ((Complex.I * (α : ℂ)) • (f : AddCircle T → ℂ)) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp
      (ContinuousMap.memLp (p := 1) AddCircle.haarAddCircle ℂ
        ((Complex.I * (α : ℂ)) • f))
  change fourierCoeff
    ((((T : ℂ) / (2 * (Real.pi : ℂ))) • (df : AddCircle T → ℂ)) +
      (Complex.I * (α : ℂ)) • (f : AddCircle T → ℂ)) n = _
  rw [fourierCoeff.add hdf hf, Pi.add_apply, fourierCoeff.const_smul,
    fourierCoeff.const_smul, fourierCoeff_circle_derivative T f df hderiv n]
  simp only [smul_eq_mul, twistedSymbol]
  push_cast
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
  field_simp [hTC, hpiC]

/-- A genuine C¹ periodic-circle function satisfies the uniform L² lower bound.

Only the derivative of the actual periodic lift and the holonomy interval
are hypotheses; the Fourier-coefficient relation is proved above. -/
theorem circleC1_twisted_lower_bound {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (f df : C(AddCircle T, ℂ))
    (hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle T))
      (df (x : AddCircle T)) x) :
    intervalGap a b * ‖toCircleL2 T f‖ ≤
      ‖toCircleL2 T (normalizedTwistedDerivative T α f df)‖ := by
  apply circleL2_lower_bound_of_coeff T ha hb hα
  intro n
  simp only [fourierCoeff_toCircleL2]
  exact fourierCoeff_normalizedTwistedDerivative T α f df hderiv n
/-- Every C¹ circle function belongs to the natural Fourier multiplier domain. -/
theorem circleC1_mem_multiplierDomain (α : ℝ) (f df : C(AddCircle T, ℂ))
    (hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle T))
      (df (x : AddCircle T)) x) :
    Memℓp (fun n => twistedSymbol α n * fourierBasis.repr (toCircleL2 T f) n) 2 := by
  have hseq : (fun n => twistedSymbol α n * fourierBasis.repr (toCircleL2 T f) n) =
      (fourierBasis.repr
        (toCircleL2 T (normalizedTwistedDerivative T α f df)) : ℤ → ℂ) := by
    funext n
    simp only [fourierBasis_repr, fourierCoeff_toCircleL2]
    exact (fourierCoeff_normalizedTwistedDerivative T α f df hderiv n).symm
  rw [hseq]
  exact lp.memℓp _

/-- On actual C¹ functions, the spectral multiplier equals the actual twisted derivative. -/
theorem circleC1_multiplier_eq_derivative (α : ℝ) (f df : C(AddCircle T, ℂ))
    (hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle T))
      (df (x : AddCircle T)) x) :
    circleTwistedMultiplier T α
      ⟨toCircleL2 T f, circleC1_mem_multiplierDomain T α f df hderiv⟩ =
      toCircleL2 T (normalizedTwistedDerivative T α f df) := by
  have hseq : twistedMultiplier α
      (⟨fourierBasis.repr (toCircleL2 T f),
        circleC1_mem_multiplierDomain T α f df hderiv⟩ : MultiplierDomain α) =
      fourierBasis.repr (toCircleL2 T (normalizedTwistedDerivative T α f df)) := by
    apply lp.ext
    funext n
    change twistedSymbol α n * fourierBasis.repr (toCircleL2 T f) n = _
    simp only [fourierBasis_repr, fourierCoeff_toCircleL2]
    exact (fourierCoeff_normalizedTwistedDerivative T α f df hderiv n).symm
  change fourierBasis.repr.symm (twistedMultiplier α _) = _
  rw [hseq]
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- The angular normalization disappears at the standard period `2π`. -/
theorem normalizedTwistedDerivative_two_pi [Fact (0 < 2 * Real.pi)]
    (α : ℝ) (f df : C(AddCircle (2 * Real.pi), ℂ)) :
    normalizedTwistedDerivative (2 * Real.pi) α f df =
      df + (Complex.I * (α : ℂ)) • f := by
  have hscalar : ((2 * Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) = 1 := by
    push_cast
    exact div_self (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [normalizedTwistedDerivative, hscalar, one_smul]

/-- The uniform L² gap for the actual raw twisted derivative on the `2π` circle. -/
theorem circleC1_raw_twisted_lower_bound [Fact (0 < 2 * Real.pi)]
    {a b α : ℝ} (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (f df : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => f (y : AddCircle (2 * Real.pi)))
        (df (x : AddCircle (2 * Real.pi))) x) :
    intervalGap a b * ‖toCircleL2 (2 * Real.pi) f‖ ≤
      ‖toCircleL2 (2 * Real.pi) (df + (Complex.I * (α : ℂ)) • f)‖ := by
  simpa only [normalizedTwistedDerivative_two_pi] using
    (circleC1_twisted_lower_bound (2 * Real.pi) ha hb hα f df hderiv)
end Circle

end KnotHolonomy.Analysis.TwistedCircleGap






