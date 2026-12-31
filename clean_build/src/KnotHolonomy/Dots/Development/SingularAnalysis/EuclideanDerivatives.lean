import KnotHolonomy.Dots.Development.SingularAnalysis.BoundedMultiplier
import KnotHolonomy.Dots.SharedGeometry

/-!
# Genuine distributional first derivatives on the fixed Euclidean H¹ domain

Mathlib uses Fourier phase `exp(-2π i ⟪x,ξ⟫)`. Consequently its Bessel H¹
norm is induced by `(1-(2π)⁻² Δ)^(1/2)` and the directional derivative bound
below has the explicit factor `2π * norm m`. The source is a real Euclidean
Hilbert space. No product/max-norm spacetime identification is assumed.
-/
noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap BoundedContinuousFunction LineDeriv

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace EuclideanDerivatives

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev H1 (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :=
  BesselPotentialSpace E F 1 2

abbrev L2 (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] := Lp F 2 (volume : Measure E)

/-- The exact normalized Fourier symbol of a directional derivative. -/
def derivativeSymbol (m x : E) : ℂ :=
  ((inner ℝ x m * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem derivativeSymbol_temperate (m : E) : (derivativeSymbol m).HasTemperateGrowth := by
  unfold derivativeSymbol
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual symbol bound, proved by Cauchy-Schwarz and the Bessel denominator. -/
theorem norm_derivativeSymbol_le (m x : E) : ‖derivativeSymbol m x‖ ≤ ‖m‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg m)
  simp only [derivativeSymbol, Complex.ofReal_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  have h₁ : |(1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)| ^ 2 = (1 + ‖x‖ ^ 2)⁻¹ := by
    rw [sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  have h₂ : |inner ℝ x m| ^ 2 ≤ ‖m‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    grw [abs_real_inner_le_norm]
    rw [mul_pow, mul_comm]
    gcongr
    simp
  grw [h₁, h₂]
  apply le_of_eq
  field_simp

def derivativeCoefficient (m : E) : E →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (derivativeSymbol m)
    (derivativeSymbol_temperate m).1.continuous ‖m‖ (norm_derivativeSymbol_le m)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem derivativeCoefficient_apply (m x : E) :
    derivativeCoefficient m x = derivativeSymbol m x := rfl

/-- Bounded Fourier multiplier, constructed by actual L² Fourier isometries. -/
def multiplier (g : E →ᵇ ℂ) : L2 E F →L[ℂ] L2 E F :=
  (Lp.fourierTransformₗᵢ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((BoundedMultiplier.clm volume g).comp
      (Lp.fourierTransformₗᵢ E F).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem multiplier_apply (g : E →ᵇ ℂ) (u : L2 E F) :
    multiplier g u = 𝓕⁻ (BoundedMultiplier.clm volume g (𝓕 u)) := rfl

theorem norm_multiplier_apply_le (g : E →ᵇ ℂ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C)
    (u : L2 E F) : ‖multiplier g u‖ ≤ C * ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ E F).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖BoundedMultiplier.clm volume g (𝓕 u)‖ ≤ C * ‖𝓕 u‖ :=
      BoundedMultiplier.linearMap_bound volume g C hC _
    _ = _ := by rw [Lp.norm_fourier_eq]

theorem multiplier_toDistribution (g : E →ᵇ ℂ) (hg : (g : E → ℂ).HasTemperateGrowth)
    (u : L2 E F) :
    (multiplier g u : 𝓢'(E, F)) = TemperedDistribution.fourierMultiplierCLM F g (u : 𝓢'(E, F)) := by
  rw [multiplier_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
    BoundedMultiplier.clm_toTemperedDistribution g hg, ← Lp.fourier_toTemperedDistribution_eq]
  rfl

/-- The inverse Bessel symbol realizing the underlying H¹ function in L². -/
def valueSymbol (x : E) : ℂ := (((1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem valueSymbol_temperate : (valueSymbol (E := E)).HasTemperateGrowth := by
  unfold valueSymbol
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_valueSymbol_le (x : E) : ‖valueSymbol x‖ ≤ 1 := by
  rw [valueSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)

def valueCoefficient : E →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup valueSymbol
    valueSymbol_temperate.1.continuous 1 norm_valueSymbol_le

/-- The underlying actual L² function of a Bessel H¹ distribution. -/
def value : H1 E F →L[ℂ] L2 E F :=
  (multiplier (F := F) (valueCoefficient (E := E))).comp
    (BesselPotentialSpace.toLpₗᵢ E F 1 2).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem value_apply (u : H1 E F) : value u = multiplier valueCoefficient u.toLp := rfl

theorem norm_value_apply_le (u : H1 E F) : ‖value u‖ ≤ ‖u‖ := by
  have h := norm_multiplier_apply_le (valueCoefficient (E := E)) 1 norm_valueSymbol_le u.toLp
  simpa only [value_apply, one_mul, BesselPotentialSpace.norm_toLp_eq] using h

theorem norm_value_le : ‖value (E := E) (F := F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simpa only [one_mul] using norm_value_apply_le u)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bessel_times_valueSymbol :
    (fun x : E => (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * valueSymbol = (fun _ => 1) := by
  funext x
  simp only [Pi.mul_apply, valueSymbol]
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  norm_num

/-- The value map represents the original tempered distribution exactly. -/
theorem value_toDistribution (u : H1 E F) : (value u : 𝓢'(E, F)) = (u : 𝓢'(E, F)) := by
  rw [value_apply, multiplier_toDistribution valueCoefficient valueSymbol_temperate,
    ← u.bessel_toDistr_eq_toLp, TemperedDistribution.besselPotential]
  change TemperedDistribution.fourierMultiplierCLM F (valueSymbol (E := E))
    (TemperedDistribution.fourierMultiplierCLM F
      (fun x : E => (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (u : 𝓢'(E, F))) = _
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (by fun_prop) valueSymbol_temperate, bessel_times_valueSymbol,
    TemperedDistribution.fourierMultiplierCLM_const]
  simp

theorem value_injective : Function.Injective (value (E := E) (F := F)) := by
  intro u v huv
  apply BesselPotentialSpace.ext
  rw [← value_toDistribution u, ← value_toDistribution v, huv]

/-- The genuine derivative block from the fixed complete Bessel-potential H¹ space. -/
def derivative (m : E) : H1 E F →L[ℂ] L2 E F :=
  (2 * (Real.pi : ℂ) * Complex.I) •
    (multiplier (F := F) (derivativeCoefficient m)).comp
      (BesselPotentialSpace.toLpₗᵢ E F 1 2).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem derivative_apply (m : E) (u : H1 E F) :
    derivative m u = (2 * (Real.pi : ℂ) * Complex.I) • multiplier (derivativeCoefficient m) u.toLp := rfl

/-- The Fourier normalization is explicit; this is a Hilbert-Euclidean directional bound. -/
theorem norm_derivative_apply_le (m : E) (u : H1 E F) :
    ‖derivative m u‖ ≤ (2 * Real.pi * ‖m‖) * ‖u‖ := by
  rw [derivative_apply, norm_smul]
  have hc : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    simp
  rw [hc]
  have h := norm_multiplier_apply_le (derivativeCoefficient m) ‖m‖
    (norm_derivativeSymbol_le m) u.toLp
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Real.pi)
  simpa only [BesselPotentialSpace.norm_toLp_eq, mul_assoc] using hmul

theorem norm_derivative_le (m : E) : ‖derivative (F := F) m‖ ≤ 2 * Real.pi * ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_derivative_apply_le m)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bessel_times_derivativeSymbol (m : E) :
    (fun x : E => (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * derivativeSymbol m =
      (fun x => (inner ℝ x m : ℂ)) := by
  funext x
  simp only [Pi.mul_apply, derivativeSymbol]
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  calc
    (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) * (inner ℝ x m * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) =
        inner ℝ x m * ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

/-- The constructed L² block is exactly the distributional derivative, not a chosen witness. -/
theorem derivative_toDistribution (m : E) (u : H1 E F) :
    (derivative m u : 𝓢'(E, F)) = ∂_{m} (u : 𝓢'(E, F)) := by
  rw [derivative_apply]
  change Lp.toTemperedDistributionCLM F volume 2
    ((2 * (Real.pi : ℂ) * Complex.I) • multiplier (derivativeCoefficient m) u.toLp) = _
  rw [map_smul, Lp.toTemperedDistributionCLM_apply, multiplier_toDistribution
    (derivativeCoefficient m) (derivativeSymbol_temperate m)]
  rw [← u.bessel_toDistr_eq_toLp, TemperedDistribution.besselPotential]
  change (2 * (Real.pi : ℂ) * Complex.I) •
    TemperedDistribution.fourierMultiplierCLM F (derivativeSymbol m)
      (TemperedDistribution.fourierMultiplierCLM F
        (fun x : E => (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (u : 𝓢'(E, F))) = _
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (derivativeSymbol_temperate m)]
  change (2 * (Real.pi : ℂ) * Complex.I) •
    TemperedDistribution.fourierMultiplierCLM F
      ((fun x : E => (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * derivativeSymbol m)
      (u : 𝓢'(E, F)) = _
  rw [bessel_times_derivativeSymbol]
  exact (TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM m (u : 𝓢'(E, F))).symm

/-- Distributional derivative equality expressed entirely through actual L² functions. -/
theorem derivative_is_weakDerivative (m : E) (u : H1 E F) :
    (derivative m u : 𝓢'(E, F)) = ∂_{m} (value u : 𝓢'(E, F)) := by
  rw [value_toDistribution]
  exact derivative_toDistribution m u

/-- The underlying complete Euclidean model is the existing shared ambient four-space. -/
abbrev AmbientH1 := H1 KnotHolonomy.Dots.SharedGeometry.E4 ℂ
abbrev AmbientL2 := L2 KnotHolonomy.Dots.SharedGeometry.E4 ℂ

theorem ambientH1_complete : CompleteSpace AmbientH1 := inferInstance

def ambientDirectionalDerivative (m : KnotHolonomy.Dots.SharedGeometry.E4) :
    AmbientH1 →L[ℂ] AmbientL2 := derivative m

theorem norm_ambientDirectionalDerivative_le (m : KnotHolonomy.Dots.SharedGeometry.E4) :
    ‖ambientDirectionalDerivative m‖ ≤ 2 * Real.pi * ‖m‖ := norm_derivative_le m

theorem ambientDirectionalDerivative_toDistribution (m : KnotHolonomy.Dots.SharedGeometry.E4)
    (u : AmbientH1) :
    (ambientDirectionalDerivative m u : 𝓢'(KnotHolonomy.Dots.SharedGeometry.E4, ℂ)) =
      ∂_{m} (u : 𝓢'(KnotHolonomy.Dots.SharedGeometry.E4, ℂ)) := derivative_toDistribution m u

/-- Standard coordinate blocks for the actual shared Euclidean four-space. -/
def ambientCoordinateDerivative (i : Fin 4) : AmbientH1 →L[ℂ] AmbientL2 :=
  derivative (EuclideanSpace.basisFun (Fin 4) ℝ i)

theorem norm_ambientCoordinateDerivative_le (i : Fin 4) :
    ‖ambientCoordinateDerivative i‖ ≤ 2 * Real.pi := by
  have h := norm_derivative_le (F := ℂ) (EuclideanSpace.basisFun (Fin 4) ℝ i)
  simpa only [ambientCoordinateDerivative, OrthonormalBasis.norm_eq_one, mul_one] using h

end EuclideanDerivatives
end KnotHolonomy.Dots.Development.SingularAnalysis
