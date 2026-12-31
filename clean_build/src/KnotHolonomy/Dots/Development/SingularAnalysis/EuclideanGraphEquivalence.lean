import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

/-!
# Explicit Euclidean Bessel/weak-derivative graph equivalence

The reverse inclusion is constructed by a bounded Fourier parametrix, not
postulated as a Sobolev norm equivalence. The base is the existing shared
Euclidean four-space; all four derivative directions are its orthonormal
basis and the `2π` Fourier convention is retained.
-/
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv BoundedContinuousFunction

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace EuclideanGraphEquivalence
open EuclideanDerivatives (AmbientH1 AmbientL2)
open EuclideanWeakGraph (AmbientWeakH1 ambientDirections)

abbrev Base := KnotHolonomy.Dots.SharedGeometry.E4

def frequency (i : Fin 4) (x : Base) : ℂ := (inner ℝ x (ambientDirections i) : ℂ)

def besselWeight (x : Base) : ℂ := (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)

def correctionSymbol (i : Fin 4) : Base → ℂ :=
  frequency i * EuclideanDerivatives.derivativeSymbol (ambientDirections i)

theorem frequency_temperate (i : Fin 4) : (frequency i).HasTemperateGrowth := by
  unfold frequency
  fun_prop

theorem correctionSymbol_temperate (i : Fin 4) : (correctionSymbol i).HasTemperateGrowth := by
  unfold correctionSymbol
  exact (frequency_temperate i).mul (EuclideanDerivatives.derivativeSymbol_temperate _)

/-- The complete symbol identity uses all four genuine Euclidean coordinate directions. -/
theorem parametrix_symbol_identity :
    EuclideanDerivatives.valueSymbol + (fun x : Base => ∑ i : Fin 4, correctionSymbol i x) = besselWeight := by
  funext x
  have hs : ∑ i : Fin 4, (inner ℝ x (ambientDirections i)) ^ 2 = ‖x‖ ^ 2 :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_sq_inner_left x
  have hr : (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) +
      (∑ i : Fin 4, inner ℝ x (ambientDirections i) *
        (inner ℝ x (ambientDirections i) * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ))) =
        (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    calc
      _ = (1 + ∑ i : Fin 4, (inner ℝ x (ambientDirections i)) ^ 2) *
          (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) := by
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) := by rw [hs]
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one (1 + ‖x‖ ^ 2)]
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
  simpa only [EuclideanDerivatives.valueSymbol, besselWeight, correctionSymbol, frequency,
    EuclideanDerivatives.derivativeSymbol, Pi.add_apply, Pi.mul_apply, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul] using congrArg Complex.ofReal hr

private theorem multiplier_add {g h : Base → ℂ} (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
    (T : 𝓢'(Base, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (g + h) T =
      TemperedDistribution.fourierMultiplierCLM ℂ g T + TemperedDistribution.fourierMultiplierCLM ℂ h T := by
  rw [TemperedDistribution.fourierMultiplierCLM_apply, TemperedDistribution.smulLeftCLM_add hg hh]
  simp only [add_apply, fourierInv_add, TemperedDistribution.fourierMultiplierCLM_apply]

/-- The exact inverse of the `2π i` directional-derivative factor. -/
def derivativeFactor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem derivativeFactor_ne_zero : derivativeFactor ≠ 0 := by
  unfold derivativeFactor
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem correction_identity (T : 𝓢'(Base, ℂ)) (i : Fin 4) :
    derivativeFactor⁻¹ • TemperedDistribution.fourierMultiplierCLM ℂ
      (EuclideanDerivatives.derivativeSymbol (ambientDirections i)) (∂_{ambientDirections i} T) =
        TemperedDistribution.fourierMultiplierCLM ℂ (correctionSymbol i) T := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    map_smul, smul_smul]
  change (derivativeFactor⁻¹ * derivativeFactor) •
    TemperedDistribution.fourierMultiplierCLM ℂ (EuclideanDerivatives.derivativeSymbol (ambientDirections i))
      (TemperedDistribution.fourierMultiplierCLM ℂ (frequency i) T) = _
  rw [inv_mul_cancel₀ derivativeFactor_ne_zero, one_smul,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (frequency_temperate i) (EuclideanDerivatives.derivativeSymbol_temperate _)]
  rfl

/-- A Fourier parametrix identity for every actual tempered distribution. -/
theorem distribution_parametrix (T : 𝓢'(Base, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ EuclideanDerivatives.valueSymbol T +
      derivativeFactor⁻¹ • ∑ i : Fin 4, TemperedDistribution.fourierMultiplierCLM ℂ
        (EuclideanDerivatives.derivativeSymbol (ambientDirections i)) (∂_{ambientDirections i} T) =
          TemperedDistribution.besselPotential Base ℂ 1 T := by
  rw [Finset.smul_sum]
  simp_rw [correction_identity]
  rw [← sum_apply,
    ← TemperedDistribution.fourierMultiplierCLM_sum ℂ (fun i _ => correctionSymbol_temperate i),
    ← multiplier_add EuclideanDerivatives.valueSymbol_temperate (by
      exact Function.HasTemperateGrowth.sum (fun i _ => correctionSymbol_temperate i))]
  rw [parametrix_symbol_identity]
  rfl

/-- Actual bounded reconstruction from value plus its four actual weak derivatives. -/
def reconstruction : AmbientWeakH1 →L[ℂ] AmbientL2 :=
  (EuclideanDerivatives.multiplier (F := ℂ) EuclideanDerivatives.valueCoefficient).comp
      (EuclideanWeakGraph.value ambientDirections) +
    derivativeFactor⁻¹ • ∑ i : Fin 4,
      (EuclideanDerivatives.multiplier (F := ℂ) (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))).comp
        (EuclideanWeakGraph.derivative ambientDirections i)

@[simp] theorem reconstruction_apply (u : AmbientWeakH1) :
    reconstruction u = EuclideanDerivatives.multiplier EuclideanDerivatives.valueCoefficient
      (EuclideanWeakGraph.value ambientDirections u) + derivativeFactor⁻¹ •
        ∑ i : Fin 4, EuclideanDerivatives.multiplier
          (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))
          (EuclideanWeakGraph.derivative ambientDirections i u) := by
  simp [reconstruction]

private theorem correctionL2_toDistribution (u : AmbientWeakH1) (i : Fin 4) :
    (EuclideanDerivatives.multiplier (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))
      (EuclideanWeakGraph.derivative ambientDirections i u) : 𝓢'(Base, ℂ)) =
        TemperedDistribution.fourierMultiplierCLM ℂ
          (EuclideanDerivatives.derivativeSymbol (ambientDirections i))
          (∂_{ambientDirections i} (EuclideanWeakGraph.value ambientDirections u : 𝓢'(Base, ℂ))) := by
  have hmul := EuclideanDerivatives.multiplier_toDistribution (E := Base) (F := ℂ)
    (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))
    (EuclideanDerivatives.derivativeSymbol_temperate (ambientDirections i))
    (EuclideanWeakGraph.derivative ambientDirections i u)
  have hder := EuclideanWeakGraph.derivative_toDistribution (E := Base) (F := ℂ) ambientDirections i u
  exact hmul.trans (congrArg
    (TemperedDistribution.fourierMultiplierCLM ℂ
      (EuclideanDerivatives.derivativeSymbol (ambientDirections i))) hder)

/-- The reconstruction equals the actual Bessel potential of the value distribution. -/
theorem reconstruction_toDistribution (u : AmbientWeakH1) :
    (reconstruction u : 𝓢'(Base, ℂ)) = TemperedDistribution.besselPotential Base ℂ 1
      (EuclideanWeakGraph.value ambientDirections u : 𝓢'(Base, ℂ)) := by
  change Lp.toTemperedDistributionCLM ℂ volume 2 (reconstruction u) = _
  rw [reconstruction_apply, map_add, map_smul, map_sum]
  simp only [Lp.toTemperedDistributionCLM_apply]
  rw [EuclideanDerivatives.multiplier_toDistribution _ EuclideanDerivatives.valueSymbol_temperate]
  simp_rw [correctionL2_toDistribution]
  exact distribution_parametrix _

theorem norm_derivativeFactor_inv : ‖derivativeFactor⁻¹‖ = 1 / (2 * Real.pi) := by
  rw [norm_inv]
  have h : ‖derivativeFactor‖ = 2 * Real.pi := by simp [derivativeFactor]
  rw [h, one_div]

/-- An explicit inverse norm constant for the four-coordinate product/max graph norm. -/
def reconstructionBound : ℝ := 1 + 4 / (2 * Real.pi)

theorem reconstructionBound_pos : 0 < reconstructionBound := by
  unfold reconstructionBound
  positivity

theorem norm_reconstruction_apply_le (u : AmbientWeakH1) :
    ‖reconstruction u‖ ≤ reconstructionBound * ‖u‖ := by
  have hv : ‖EuclideanDerivatives.multiplier EuclideanDerivatives.valueCoefficient
      (EuclideanWeakGraph.value ambientDirections u)‖ ≤ ‖u‖ := by
    have h := EuclideanDerivatives.norm_multiplier_apply_le EuclideanDerivatives.valueCoefficient 1
      EuclideanDerivatives.norm_valueSymbol_le (EuclideanWeakGraph.value ambientDirections u)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using EuclideanWeakGraph.norm_value_apply_le ambientDirections u)
  have hd : ∀ i : Fin 4, ‖EuclideanDerivatives.multiplier
      (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))
      (EuclideanWeakGraph.derivative ambientDirections i u)‖ ≤ ‖u‖ := by
    intro i
    have h := EuclideanDerivatives.norm_multiplier_apply_le
      (EuclideanDerivatives.derivativeCoefficient (ambientDirections i)) ‖ambientDirections i‖
      (EuclideanDerivatives.norm_derivativeSymbol_le (ambientDirections i))
      (EuclideanWeakGraph.derivative ambientDirections i u)
    have hn : ‖ambientDirections i‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i
    rw [hn, one_mul] at h
    exact h.trans (EuclideanWeakGraph.norm_derivative_apply_le ambientDirections i u)
  have hsum : ‖∑ i : Fin 4, EuclideanDerivatives.multiplier
      (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))
      (EuclideanWeakGraph.derivative ambientDirections i u)‖ ≤ 4 * ‖u‖ := by
    calc
      _ ≤ ∑ i : Fin 4, ‖EuclideanDerivatives.multiplier
          (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))
          (EuclideanWeakGraph.derivative ambientDirections i u)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, ‖u‖ := Finset.sum_le_sum (fun i _ => hd i)
      _ = _ := by simp
  rw [reconstruction_apply]
  calc
    _ ≤ ‖EuclideanDerivatives.multiplier EuclideanDerivatives.valueCoefficient
          (EuclideanWeakGraph.value ambientDirections u)‖ +
        ‖derivativeFactor⁻¹ • ∑ i : Fin 4, EuclideanDerivatives.multiplier
          (EuclideanDerivatives.derivativeCoefficient (ambientDirections i))
          (EuclideanWeakGraph.derivative ambientDirections i u)‖ := norm_add_le _ _
    _ ≤ ‖u‖ + ‖derivativeFactor⁻¹‖ * (4 * ‖u‖) := by
      rw [norm_smul]
      exact add_le_add hv (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
    _ = _ := by rw [norm_derivativeFactor_inv, reconstructionBound]; ring

/-- The reverse map is an explicit Bessel reconstruction of the actual weak graph. -/
def fromWeak : AmbientWeakH1 →L[ℂ] AmbientH1 :=
  (BesselPotentialSpace.toLpₗᵢ Base ℂ 1 2).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp reconstruction

@[simp] theorem fromWeak_apply (u : AmbientWeakH1) :
    fromWeak u = BesselPotentialSpace.ofLp 1 (reconstruction u) := rfl

theorem norm_fromWeak_apply_le (u : AmbientWeakH1) : ‖fromWeak u‖ ≤ reconstructionBound * ‖u‖ := by
  change ‖(BesselPotentialSpace.toLpₗᵢ Base ℂ 1 2).symm (reconstruction u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact norm_reconstruction_apply_le u

theorem norm_fromWeak_le : ‖fromWeak‖ ≤ reconstructionBound :=
  ContinuousLinearMap.opNorm_le_bound _ reconstructionBound_pos.le norm_fromWeak_apply_le

/-- The reverse map recovers the original distribution, proving membership rather than assuming it. -/
theorem fromWeak_toDistribution (u : AmbientWeakH1) :
    (fromWeak u : 𝓢'(Base, ℂ)) = (EuclideanWeakGraph.value ambientDirections u : 𝓢'(Base, ℂ)) := by
  change TemperedDistribution.besselPotential Base ℂ (-1) (reconstruction u : 𝓢'(Base, ℂ)) = _
  rw [reconstruction_toDistribution]
  simp

theorem value_fromWeak (u : AmbientWeakH1) :
    EuclideanDerivatives.value (fromWeak u) = EuclideanWeakGraph.value ambientDirections u := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := (volume : Measure Base)) (p := 2))
  change (EuclideanDerivatives.value (fromWeak u) : 𝓢'(Base, ℂ)) =
    (EuclideanWeakGraph.value ambientDirections u : 𝓢'(Base, ℂ))
  rw [EuclideanDerivatives.value_toDistribution, fromWeak_toDistribution]

@[simp] theorem fromWeak_left (u : AmbientH1) :
    fromWeak (EuclideanWeakGraph.ambientBesselToWeak u) = u := by
  apply EuclideanDerivatives.value_injective
  rw [value_fromWeak]
  rfl

@[simp] theorem fromWeak_right (u : AmbientWeakH1) :
    EuclideanWeakGraph.ambientBesselToWeak (fromWeak u) = u := by
  apply EuclideanWeakGraph.value_injective ambientDirections
  change EuclideanDerivatives.value (fromWeak u) = _
  exact value_fromWeak u

/-- Actual continuous linear equivalence between the Euclidean Bessel and weak-derivative domains. -/
def besselWeakEquiv : AmbientH1 ≃L[ℂ] AmbientWeakH1 :=
  ContinuousLinearEquiv.equivOfInverse EuclideanWeakGraph.ambientBesselToWeak fromWeak
    fromWeak_left fromWeak_right

theorem besselWeak_forward_bound (u : AmbientH1) :
    ‖besselWeakEquiv u‖ ≤ max 1 (2 * Real.pi) * ‖u‖ := EuclideanWeakGraph.norm_fromAmbientBessel_le u

theorem besselWeak_inverse_bound (u : AmbientWeakH1) :
    ‖besselWeakEquiv.symm u‖ ≤ (1 + 4 / (2 * Real.pi)) * ‖u‖ := norm_fromWeak_apply_le u

end EuclideanGraphEquivalence
end KnotHolonomy.Dots.Development.SingularAnalysis
