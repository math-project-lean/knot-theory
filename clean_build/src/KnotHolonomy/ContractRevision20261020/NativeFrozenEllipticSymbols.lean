import KnotHolonomy.ContractRevision20261020.NativeBesselFourierGain

/-! Genuine frozen elliptic resolvent symbols for an arbitrary
invertible real linear frame. The quadratic form is the actual norm of
Aξ, so ellipticity bounds are proved from A⁻¹ and never supplied as an
unproved norm estimate. The first resolvent gains one order, the zeroth
gains two, and the second is bounded on each actual Bessel space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution
open scoped Topology BesselPotentialSpace SchwartzMap Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def nativeFrozenInverseFrameNorm (A : V ≃L[ℝ] V) : ℝ :=
  ‖A.symm.toContinuousLinearMap‖

theorem nativeFrozenInverseFrameNorm_nonneg (A : V ≃L[ℝ] V) :
    0 ≤ nativeFrozenInverseFrameNorm A := norm_nonneg _

theorem nativeFrozenFrame_norm_le (A : V ≃L[ℝ] V) (x : V) :
    ‖x‖ ≤ nativeFrozenInverseFrameNorm A * ‖A x‖ := by
  calc
    ‖x‖ = ‖A.symm (A x)‖ := by rw [A.symm_apply_apply]
    _ ≤ _ := A.symm.toContinuousLinearMap.le_opNorm (A x)

theorem nativeFrozenFrame_sq_le (A : V ≃L[ℝ] V) (x : V) :
    ‖x‖^2 ≤ (nativeFrozenInverseFrameNorm A)^2 * ‖A x‖^2 := by
  simpa only [mul_pow] using
    pow_le_pow_left₀ (norm_nonneg x) (nativeFrozenFrame_norm_le A x) 2

theorem nativeFrozenFrame_sq_denominator_le (A : V ≃L[ℝ] V) (x : V) :
    ‖x‖^2 ≤ (nativeFrozenInverseFrameNorm A)^2 * (1+‖A x‖^2) := by
  exact (nativeFrozenFrame_sq_le A x).trans
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

theorem nativeFrozenFrame_first_denominator_le (A : V ≃L[ℝ] V) (x : V) :
    (1+‖x‖)*‖x‖ ≤
      (nativeFrozenInverseFrameNorm A+(nativeFrozenInverseFrameNorm A)^2) * (1+‖A x‖^2) := by
  have hy : ‖A x‖ ≤ 1+‖A x‖^2 := by nlinarith [sq_nonneg (‖A x‖-1/2)]
  have hfirst : ‖x‖ ≤ nativeFrozenInverseFrameNorm A*(1+‖A x‖^2) :=
    (nativeFrozenFrame_norm_le A x).trans
      (mul_le_mul_of_nonneg_left hy (nativeFrozenInverseFrameNorm_nonneg A))
  nlinarith [nativeFrozenFrame_sq_denominator_le A x]

def nativeFrozenResolventSymbol (A : V ≃L[ℝ] V) : V → ℂ :=
  fun x => ((1+‖A x‖^2)^(-1 : ℝ) : ℝ)

def nativeFrozenFirstSymbol (A : V ≃L[ℝ] V) (m : V) : V → ℂ :=
  fun x => ((inner ℝ x m : ℝ) : ℂ) * nativeFrozenResolventSymbol A x

def nativeFrozenSecondSymbol (A : V ≃L[ℝ] V) (m l : V) : V → ℂ :=
  fun x => ((inner ℝ x m * inner ℝ x l : ℝ) : ℂ) * nativeFrozenResolventSymbol A x

theorem nativeFrozenResolventSymbol_temperate (A : V ≃L[ℝ] V) :
    (nativeFrozenResolventSymbol A).HasTemperateGrowth := by
  exact Complex.hasTemperateGrowth_ofReal.comp
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-1 : ℝ)).comp A.hasTemperateGrowth)

theorem nativeFrozenFirstSymbol_temperate (A : V ≃L[ℝ] V) (m : V) :
    (nativeFrozenFirstSymbol A m).HasTemperateGrowth := by
  unfold nativeFrozenFirstSymbol
  have hi : (fun x : V => ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  exact hi.mul (nativeFrozenResolventSymbol_temperate A)

theorem nativeFrozenSecondSymbol_temperate (A : V ≃L[ℝ] V) (m l : V) :
    (nativeFrozenSecondSymbol A m l).HasTemperateGrowth := by
  unfold nativeFrozenSecondSymbol
  have hi : (fun x : V => ((inner ℝ x m * inner ℝ x l : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  exact hi.mul (nativeFrozenResolventSymbol_temperate A)

theorem nativeFrozenResolventSymbol_norm_le (A : V ≃L[ℝ] V) (x : V) :
    ‖nativeFrozenResolventSymbol A x‖ ≤ 1 := by
  simp only [nativeFrozenResolventSymbol,Real.rpow_neg_one,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖A x‖])

/-- Two-order smoothing of the literal frozen inverse. -/
theorem nativeFrozenResolventSymbol_weighted_two_bound (A : V ≃L[ℝ] V) (x : V) :
    ‖nativeBesselWeightedSymbol 0 2 (nativeFrozenResolventSymbol A) x‖ ≤
      1+(nativeFrozenInverseFrameNorm A)^2 := by
  have hd : 0 < 1+‖A x‖^2 := by positivity
  simp only [nativeBesselWeightedSymbol,Pi.mul_apply,nativeFrozenResolventSymbol,
    sub_zero,div_self (show (2 : ℝ) ≠ 0 by norm_num),Real.rpow_one,
    Real.rpow_neg_one,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ hd]
  nlinarith [nativeFrozenFrame_sq_le A x,sq_nonneg ‖A x‖,
    sq_nonneg (nativeFrozenInverseFrameNorm A)]

/-- One-order smoothing of the literal inverse followed by a real
directional Fourier symbol, with the actual inverse-frame constant. -/
theorem nativeFrozenFirstSymbol_weighted_one_bound (A : V ≃L[ℝ] V) (m x : V) :
    ‖nativeBesselWeightedSymbol 0 1 (nativeFrozenFirstSymbol A m) x‖ ≤
      (nativeFrozenInverseFrameNorm A+(nativeFrozenInverseFrameNorm A)^2)*‖m‖ := by
  have hd : 0 < 1+‖A x‖^2 := by positivity
  have hw : Real.sqrt (1+‖x‖^2) ≤ 1+‖x‖ := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg x]⟩
  have hi : |inner ℝ x m| ≤ ‖x‖*‖m‖ := abs_real_inner_le_norm x m
  have hnum : Real.sqrt (1+‖x‖^2)*|inner ℝ x m| ≤
      ((1+‖x‖)*‖x‖)*‖m‖ := by
    calc
      _ ≤ (1+‖x‖)*(‖x‖*‖m‖) :=
        mul_le_mul hw hi (abs_nonneg _) (by positivity)
      _ = _ := by ring
  simp only [nativeBesselWeightedSymbol,Pi.mul_apply,nativeFrozenFirstSymbol,
    nativeFrozenResolventSymbol,sub_zero,Real.rpow_neg_one,Complex.norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ (1+‖A x‖^2)⁻¹ by positivity),
    abs_of_nonneg (show 0 ≤ (1+‖x‖^2)^(1/2 : ℝ) by positivity),← Real.sqrt_eq_rpow]
  calc
    _ = (Real.sqrt (1+‖x‖^2)*|inner ℝ x m|)/(1+‖A x‖^2) := by rw [div_eq_mul_inv]; ring
    _ ≤ (((1+‖x‖)*‖x‖)*‖m‖)/(1+‖A x‖^2) :=
      div_le_div_of_nonneg_right hnum hd.le
    _ ≤ _ := by
      rw [div_le_iff₀ hd]
      have h := mul_le_mul_of_nonneg_right (nativeFrozenFrame_first_denominator_le A x)
        (norm_nonneg m)
      convert h using 1 <;> ring

/-- The literal two-derivative inverse is bounded without any
derivative or regularity premise about the input distribution. -/
theorem nativeFrozenSecondSymbol_norm_le (A : V ≃L[ℝ] V) (m l x : V) :
    ‖nativeFrozenSecondSymbol A m l x‖ ≤
      (nativeFrozenInverseFrameNorm A)^2*‖m‖*‖l‖ := by
  have hd : 0 < 1+‖A x‖^2 := by positivity
  have hnum : |inner ℝ x m| * |inner ℝ x l| ≤ ‖x‖^2*‖m‖*‖l‖ := by
    calc
      _ ≤ (‖x‖*‖m‖)*(‖x‖*‖l‖) := mul_le_mul
        (abs_real_inner_le_norm x m) (abs_real_inner_le_norm x l)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  simp only [nativeFrozenSecondSymbol,nativeFrozenResolventSymbol,Real.rpow_neg_one,
    Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  rw [abs_of_nonneg (show 0 ≤ (1+‖A x‖^2)⁻¹ by positivity),← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right hnum hd.le).trans
  rw [div_le_iff₀ hd]
  have h := mul_le_mul_of_nonneg_right (nativeFrozenFrame_sq_denominator_le A x)
    (mul_nonneg (norm_nonneg m) (norm_nonneg l))
  convert h using 1 <;> ring

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
