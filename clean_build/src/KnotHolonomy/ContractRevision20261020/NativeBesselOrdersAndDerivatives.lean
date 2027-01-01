import KnotHolonomy.ContractRevision20261020.NativeBesselFourierOperators

/-! Exact Bessel order shifts and quantitative distributional derivatives.
All maps act on the stored actual tempered distribution. The shift is
isometric because it retains the very same weighted L² witness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BesselPotentialSpace LineDeriv Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The original Bessel multiplier of order s−t sends the stored H^s
distribution into H^t with exactly the same weighted L² witness. -/
def nativeBesselOrderValue (s t : ℝ) (u : H^{s}(V,W)) : H^{t}(V,W) where
  toDistr := besselPotential V W (s-t) u.toDistr
  toLp := u.toLp
  bessel_toDistr_eq_toLp := by
    rw [besselPotential_besselPotential_apply]
    convert u.bessel_toDistr_eq_toLp using 1 <;> congr 1 <;> ring

@[simp]
theorem nativeBesselOrderValue_toDistr (s t : ℝ) (u : H^{s}(V,W)) :
    (nativeBesselOrderValue s t u).toDistr =
      besselPotential V W (s-t) u.toDistr := rfl

@[simp]
theorem nativeBesselOrderValue_norm (s t : ℝ) (u : H^{s}(V,W)) :
    ‖nativeBesselOrderValue s t u‖ = ‖u‖ := rfl

/-- The order-shifting Bessel potential as its genuine isometry. -/
def nativeBesselOrderEquiv (s t : ℝ) : H^{s}(V,W) ≃ₗᵢ[ℂ] H^{t}(V,W) where
  toFun := nativeBesselOrderValue s t
  invFun := nativeBesselOrderValue t s
  left_inv u := BesselPotentialSpace.injective_toLp V W s 2 rfl
  right_inv u := BesselPotentialSpace.injective_toLp V W t 2 rfl
  map_add' u v := by
    apply BesselPotentialSpace.ext
    exact (besselPotential V W (s-t)).map_add u.toDistr v.toDistr
  map_smul' c u := by
    apply BesselPotentialSpace.ext
    exact (besselPotential V W (s-t)).map_smul c u.toDistr
  norm_map' _ := rfl

@[simp]
theorem nativeBesselOrderEquiv_toDistr (s t : ℝ) (u : H^{s}(V,W)) :
    (nativeBesselOrderEquiv (W := W) s t u).toDistr =
      besselPotential V W (s-t) u.toDistr := rfl

/-- The regularized directional symbol, with the Fourier convention of
the pinned distribution library. -/
def nativeBesselDirectionalSymbol (m : V) : V → ℂ :=
  fun x => (inner ℝ x m * (1 + ‖x‖^2)^(-1/2 : ℝ) : ℝ)

theorem nativeBesselDirectionalSymbol_temperate (m : V) :
    (nativeBesselDirectionalSymbol m).HasTemperateGrowth := by
  unfold nativeBesselDirectionalSymbol
  fun_prop

/-- The literal regularized directional symbol is bounded by the length
of that same direction. -/
theorem nativeBesselDirectionalSymbol_norm_le (m x : V) :
    ‖nativeBesselDirectionalSymbol m x‖ ≤ ‖m‖ := by
  unfold nativeBesselDirectionalSymbol
  apply le_of_sq_le_sq _ (by positivity)
  simp only [Complex.ofReal_mul, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  have h₁ : |(1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)| ^ 2 = (1 + ‖x‖ ^ 2)⁻¹ := by
    field_simp
    norm_cast
    rw [Real.rpow_neg (by positivity), sq_abs, inv_pow]
    field_simp
    calc
      _ = ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]; simp
      _ = _ := by simp
  have h₂ : |inner ℝ x m| ^ 2 ≤ ‖m‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    grw [abs_real_inner_le_norm]
    rw [mul_pow, mul_comm]
    gcongr
    simp
  grw [h₁, h₂]
  apply le_of_eq
  field_simp

/-- The genuine directional derivative H^s→H^(s−1), built from the
actual regularized symbol and the exact order-shifting isometry. -/
def nativeBesselDirectionalDerivative (s : ℝ) (m : V) :
    H^{s}(V,W) →L[ℂ] H^{s-1}(V,W) :=
  (nativeBesselOrderEquiv (W := W) s (s-1)).toContinuousLinearEquiv.toContinuousLinearMap
    ∘L ((2 * π * Complex.I) •
      nativeBesselFourierOperator s (nativeBesselDirectionalSymbol m)
        (nativeBesselDirectionalSymbol_temperate m) ‖m‖ (norm_nonneg m)
        (nativeBesselDirectionalSymbol_norm_le m))

/-- This is exactly differentiation of the original tempered
distribution; no new distribution or derivative witness is substituted. -/
@[simp]
theorem nativeBesselDirectionalDerivative_toDistr (s : ℝ) (m : V)
    (u : H^{s}(V,W)) :
    (nativeBesselDirectionalDerivative s m u).toDistr = ∂_{m} u.toDistr := by
  change besselPotential V W (s-(s-1))
    ((2*π*Complex.I) • fourierMultiplierCLM W (nativeBesselDirectionalSymbol m)
      u.toDistr) = ∂_{m} u.toDistr
  have hreg := besselPotential_neg_one_lineDerivOp_eq (m := m) u.toDistr
  change besselPotential V W (-1) (∂_{m} u.toDistr) =
    (2*π*Complex.I) • fourierMultiplierCLM W (nativeBesselDirectionalSymbol m)
      u.toDistr at hreg
  rw [← hreg, besselPotential_besselPotential_apply]
  have hzero : -1 + (s-(s-1)) = 0 := by ring
  rw [hzero, besselPotential_zero]
  rfl

/-- A uniform quantitative bound for the same derivative at every real
Sobolev order. -/
theorem nativeBesselDirectionalDerivative_norm_le (s : ℝ) (m : V)
    (u : H^{s}(V,W)) :
    ‖nativeBesselDirectionalDerivative s m u‖ ≤
      (‖(2*π*Complex.I : ℂ)‖ * ‖m‖) * ‖u‖ := by
  change ‖nativeBesselOrderValue s (s-1)
    ((2*π*Complex.I) • nativeBesselFourierValue s
      (nativeBesselDirectionalSymbol m) (nativeBesselDirectionalSymbol_temperate m)
      ‖m‖ (nativeBesselDirectionalSymbol_norm_le m) u)‖ ≤ _
  rw [nativeBesselOrderValue_norm, norm_smul]
  calc
    _ ≤ ‖(2*π*Complex.I : ℂ)‖ * (‖m‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left
        (nativeBesselFourierValue_norm_le s (nativeBesselDirectionalSymbol m)
          (nativeBesselDirectionalSymbol_temperate m) ‖m‖ (norm_nonneg m)
          (nativeBesselDirectionalSymbol_norm_le m) u) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem nativeBesselDirectionalDerivative_operatorNorm_le (s : ℝ) (m : V) :
    ‖(nativeBesselDirectionalDerivative (W := W) s m)‖ ≤
      ‖(2*π*Complex.I : ℂ)‖ * ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (nativeBesselDirectionalDerivative_norm_le s m)

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
