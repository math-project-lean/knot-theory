import KnotHolonomy.Dots.Development.SingularAnalysis.CoulombASDEnergy

/-!
# Proved diagonal bridge to the unscaled Coulomb/self-dual block

The normalized operator has components (d*, sqrt(2) d+). This file keeps the
Coulomb component fixed and scales the three self-dual coordinates by
1/sqrt(2), proving both inverse identities and the exact norm bounds.
No orientation or index conclusion is inferred from this scaling.
-/
noncomputable section
open MeasureTheory
open scoped Matrix

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace CoulombASD

/-- A real diagonal scaling of the three self-dual target coordinates. -/
def targetScale (c : ℝ) (a : Coeff) : Coeff :=
  WithLp.toLp 2 ![a 0, (c : ℂ) * a 1, (c : ℂ) * a 2, (c : ℂ) * a 3]

def targetScaleLinearMap (c : ℝ) : Coeff →ₗ[ℂ] Coeff where
  toFun := targetScale c
  map_add' a b := by ext i; fin_cases i <;> simp [targetScale, mul_add]
  map_smul' z a := by ext i; fin_cases i <;> simp [targetScale, smul_eq_mul] <;> ring

def targetScaleCLM (c : ℝ) : Coeff →L[ℂ] Coeff := (targetScaleLinearMap c).toContinuousLinearMap

@[simp] theorem targetScaleCLM_apply (c : ℝ) (a : Coeff) : targetScaleCLM c a = targetScale c a := rfl

@[simp] theorem targetScale_one (a : Coeff) : targetScale 1 a = a := by
  ext i
  fin_cases i <;> simp [targetScale]

theorem targetScale_comp (c d : ℝ) (a : Coeff) :
    targetScale c (targetScale d a) = targetScale (c * d) a := by
  ext i
  fin_cases i <;> simp [targetScale, mul_assoc]

private theorem coeff_norm_sq (a : Coeff) :
    ‖a‖ ^ 2 = ‖a 0‖ ^ 2 + (‖a 1‖ ^ 2 + (‖a 2‖ ^ 2 + ‖a 3‖ ^ 2)) := by
  simpa [Fin.sum_univ_succ] using EuclideanSpace.norm_sq_eq a

theorem targetScale_norm_sq (c : ℝ) (a : Coeff) :
    ‖targetScale c a‖ ^ 2 = ‖a 0‖ ^ 2 + c ^ 2 * (‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 + ‖a 3‖ ^ 2) := by
  rw [coeff_norm_sq]
  simp [targetScale, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  ring

/-- Inverse normalization for the self-dual target coordinates. -/
def denormalize : Coeff →L[ℂ] Coeff := targetScaleCLM (Real.sqrt 2)⁻¹

/-- Forward normalization; the ordinary self-dual component has the usual Hilbert norm. -/
def normalize : Coeff →L[ℂ] Coeff := targetScaleCLM (Real.sqrt 2)

theorem denormalize_norm_le (a : Coeff) : ‖denormalize a‖ ≤ ‖a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg a)
  change ‖targetScale (Real.sqrt 2)⁻¹ a‖ ^ 2 ≤ _
  rw [targetScale_norm_sq, inv_pow, Real.sq_sqrt (by norm_num), coeff_norm_sq]
  nlinarith [sq_nonneg ‖a 1‖, sq_nonneg ‖a 2‖, sq_nonneg ‖a 3‖]

theorem normalize_norm_le (a : Coeff) : ‖normalize a‖ ≤ Real.sqrt 2 * ‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  change ‖targetScale (Real.sqrt 2) a‖ ^ 2 ≤ _
  rw [targetScale_norm_sq, mul_pow, Real.sq_sqrt (by norm_num), coeff_norm_sq]
  nlinarith [sq_nonneg ‖a 0‖]

theorem norm_denormalize_le : ‖denormalize‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simpa only [one_mul] using denormalize_norm_le a)

theorem norm_normalize_le : ‖normalize‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) normalize_norm_le

@[simp] theorem normalize_denormalize (a : Coeff) : normalize (denormalize a) = a := by
  change targetScale (Real.sqrt 2) (targetScale (Real.sqrt 2)⁻¹ a) = a
  rw [targetScale_comp, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), targetScale_one]

@[simp] theorem denormalize_normalize (a : Coeff) : denormalize (normalize a) = a := by
  change targetScale (Real.sqrt 2)⁻¹ (targetScale (Real.sqrt 2) a) = a
  rw [targetScale_comp, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), targetScale_one]

/-- The proved target equivalence, with no appeal to index invariance. -/
def normalizationEquiv : Coeff ≃L[ℂ] Coeff :=
  ContinuousLinearEquiv.equivOfInverse normalize denormalize denormalize_normalize normalize_denormalize

/-- The unscaled differential block, with its three self-dual coordinates divided by sqrt(2). -/
def unscaledOperator : OneFormH1 →L[ℂ] TargetL2 := (denormalize.compLpL 2 volume).comp flatOperator

@[simp] theorem unscaledOperator_apply (u : OneFormH1) :
    unscaledOperator u = denormalize.compLp (flatOperator u) := rfl

/-- Actual inverse normalization at the L² operator level. -/
theorem normalize_unscaledOperator (u : OneFormH1) : normalize.compLp (unscaledOperator u) = flatOperator u := by
  apply Lp.ext
  filter_upwards [normalize.coeFn_compLp (unscaledOperator u), denormalize.coeFn_compLp (flatOperator u)] with x hn hd
  rw [unscaledOperator_apply] at hn ⊢
  rw [hn, hd, normalize_denormalize]

/-- The unscaled target has no larger L² norm. -/
theorem norm_unscaledOperator_apply_le (u : OneFormH1) : ‖unscaledOperator u‖ ≤ ‖flatOperator u‖ := by
  rw [unscaledOperator_apply]
  exact (denormalize.norm_compLp_le _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right norm_denormalize_le (norm_nonneg (flatOperator u)))

/-- The precise bounded reverse bridge has the factor sqrt(2). -/
theorem norm_flatOperator_apply_le_unscaled (u : OneFormH1) :
    ‖flatOperator u‖ ≤ Real.sqrt 2 * ‖unscaledOperator u‖ := by
  rw [← normalize_unscaledOperator u]
  exact (normalize.norm_compLp_le _).trans
    (mul_le_mul_of_nonneg_right norm_normalize_le (norm_nonneg (unscaledOperator u)))

theorem unscaled_graph_estimate (u : OneFormH1) :
    ‖u‖ ≤ ‖EuclideanDerivatives.value u‖ + (Real.sqrt 2 / (2 * Real.pi)) * ‖unscaledOperator u‖ := by
  have h := flat_graph_estimate u
  have hn := mul_le_mul_of_nonneg_left (norm_flatOperator_apply_le_unscaled u)
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)
  calc
    ‖u‖ ≤ ‖EuclideanDerivatives.value u‖ + (2 * Real.pi)⁻¹ * ‖flatOperator u‖ := h
    _ ≤ ‖EuclideanDerivatives.value u‖ + (2 * Real.pi)⁻¹ * (Real.sqrt 2 * ‖unscaledOperator u‖) :=
      add_le_add le_rfl hn
    _ = _ := by ring

theorem norm_unscaledOperator_le : ‖unscaledOperator‖ ≤ 2 * Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  exact (norm_unscaledOperator_apply_le u).trans
    ((flatOperator.le_opNorm u).trans (mul_le_mul_of_nonneg_right norm_flatOperator_le (norm_nonneg u)))

/-- The unscaled operator has the actual coordinate derivative expression on the dense Schwartz core. -/
theorem unscaledOperator_onSchwartz_ae (a : SchwartzMap Base Coeff) :
    unscaledOperator (EuclideanSchwartzCore.lift a) =ᵐ[volume]
      (fun x => targetScale (Real.sqrt 2)⁻¹ (applyDerivative (fderiv ℝ (fun y => a y) x))) := by
  rw [unscaledOperator_apply]
  filter_upwards [denormalize.coeFn_compLp (flatOperator (EuclideanSchwartzCore.lift a)),
    flatOperator_onSchwartz_ae a] with x hc hd
  rw [hc, hd]
  rfl

def unscaledGraphMap : OneFormH1 →L[ℂ] (TargetL2 × TargetL2) :=
  EuclideanDerivatives.value.prod unscaledOperator

theorem unscaledGraph_isClosed : IsClosed (Set.range unscaledGraphMap) := by
  have hc : 0 ≤ 1 + Real.sqrt 2 / (2 * Real.pi) := by positivity
  have ha : AntilipschitzWith ⟨1 + Real.sqrt 2 / (2 * Real.pi), hc⟩ unscaledGraphMap := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro u
    have hv : ‖EuclideanDerivatives.value u‖ ≤ ‖unscaledGraphMap u‖ := le_max_left _ _
    have hd : ‖unscaledOperator u‖ ≤ ‖unscaledGraphMap u‖ := le_max_right _ _
    have h := unscaled_graph_estimate u
    change ‖u‖ ≤ (1 + Real.sqrt 2 / (2 * Real.pi)) * ‖unscaledGraphMap u‖
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ Real.sqrt 2 / (2 * Real.pi) by positivity)]
  exact ha.isClosed_range unscaledGraphMap.uniformContinuous

end CoulombASD
end KnotHolonomy.Dots.Development.SingularAnalysis
