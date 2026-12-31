import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombRealCore

/-!
# Proved diagonal bridge to the unscaled Coulomb/self-dual block

The normalized operator has components (d*, sqrt(2) d+). This file keeps the
Coulomb component fixed and scales the three self-dual coordinates by
1/sqrt(2), proving both inverse identities and the exact norm bounds.
No orientation or index conclusion is inferred from this scaling.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace SU2OneForm

/-- A real diagonal scaling of the three self-dual target coordinates. -/
def targetScale (c : ℝ) (a : RealForm) : RealForm :=
  WithLp.toLp 2 ![a 0, c • a 1, c • a 2, c • a 3]

def targetScaleLinearMap (c : ℝ) : RealForm →ₗ[ℝ] RealForm where
  toFun := targetScale c
  map_add' a b := by apply PiLp.ext; intro i; fin_cases i <;> simp [targetScale, smul_add]
  map_smul' z a := by apply PiLp.ext; intro i; fin_cases i <;> simp [targetScale, smul_smul, mul_comm]

def targetScaleCLM (c : ℝ) : RealForm →L[ℝ] RealForm := (targetScaleLinearMap c).toContinuousLinearMap

@[simp] theorem targetScaleCLM_apply (c : ℝ) (a : RealForm) : targetScaleCLM c a = targetScale c a := rfl

@[simp] theorem targetScale_one (a : RealForm) : targetScale 1 a = a := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [targetScale]

theorem targetScale_comp (c d : ℝ) (a : RealForm) :
    targetScale c (targetScale d a) = targetScale (c * d) a := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [targetScale, smul_smul]

private theorem coeff_norm_sq (a : RealForm) :
    ‖a‖ ^ 2 = ‖a 0‖ ^ 2 + (‖a 1‖ ^ 2 + (‖a 2‖ ^ 2 + ‖a 3‖ ^ 2)) := by
  simpa [Fin.sum_univ_succ] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) a

theorem targetScale_norm_sq (c : ℝ) (a : RealForm) :
    ‖targetScale c a‖ ^ 2 = ‖a 0‖ ^ 2 + c ^ 2 * (‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 + ‖a 3‖ ^ 2) := by
  rw [coeff_norm_sq]
  simp [targetScale, norm_smul, Real.norm_eq_abs, mul_pow]
  ring

/-- Inverse normalization for the self-dual target coordinates. -/
def denormalize : RealForm →L[ℝ] RealForm := targetScaleCLM (Real.sqrt 2)⁻¹

/-- Forward normalization; the ordinary self-dual component has the usual Hilbert norm. -/
def normalize : RealForm →L[ℝ] RealForm := targetScaleCLM (Real.sqrt 2)

theorem denormalize_norm_le (a : RealForm) : ‖denormalize a‖ ≤ ‖a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg a)
  change ‖targetScale (Real.sqrt 2)⁻¹ a‖ ^ 2 ≤ _
  rw [targetScale_norm_sq, inv_pow, Real.sq_sqrt (by norm_num), coeff_norm_sq]
  nlinarith [sq_nonneg ‖a 1‖, sq_nonneg ‖a 2‖, sq_nonneg ‖a 3‖]

theorem normalize_norm_le (a : RealForm) : ‖normalize a‖ ≤ Real.sqrt 2 * ‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  change ‖targetScale (Real.sqrt 2) a‖ ^ 2 ≤ _
  rw [targetScale_norm_sq, mul_pow, Real.sq_sqrt (by norm_num), coeff_norm_sq]
  nlinarith [sq_nonneg ‖a 0‖]

theorem norm_denormalize_le : ‖denormalize‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simpa only [one_mul] using denormalize_norm_le a)

theorem norm_normalize_le : ‖normalize‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) normalize_norm_le

@[simp] theorem normalize_denormalize (a : RealForm) : normalize (denormalize a) = a := by
  change targetScale (Real.sqrt 2) (targetScale (Real.sqrt 2)⁻¹ a) = a
  rw [targetScale_comp, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), targetScale_one]

@[simp] theorem denormalize_normalize (a : RealForm) : denormalize (normalize a) = a := by
  change targetScale (Real.sqrt 2)⁻¹ (targetScale (Real.sqrt 2) a) = a
  rw [targetScale_comp, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), targetScale_one]

/-- The proved target equivalence, with no appeal to index invariance. -/
def normalizationEquiv : RealForm ≃L[ℝ] RealForm :=
  ContinuousLinearEquiv.equivOfInverse normalize denormalize denormalize_normalize normalize_denormalize


/-- Norm of the actual real normalized differential block. -/
theorem norm_physicalFlatOperator_le : ‖physicalFlatOperator‖ ≤ 2 * Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [norm_physicalFlatOperator]
  exact (flatOperator.le_opNorm u.val).trans
    (mul_le_mul_of_nonneg_right norm_flatOperator_le (norm_nonneg _))

/-- The unscaled differential block, with its three self-dual coordinates divided by sqrt(2). -/
def unscaledOperator : PhysicalH1 →L[ℝ] RealL2 := (denormalize.compLpL 2 volume).comp physicalFlatOperator

@[simp] theorem unscaledOperator_apply (u : PhysicalH1) :
    unscaledOperator u = denormalize.compLp (physicalFlatOperator u) := rfl

/-- Actual inverse normalization at the L² operator level. -/
theorem normalize_unscaledOperator (u : PhysicalH1) : normalize.compLp (unscaledOperator u) = physicalFlatOperator u := by
  apply Lp.ext
  filter_upwards [normalize.coeFn_compLp (unscaledOperator u), denormalize.coeFn_compLp (physicalFlatOperator u)] with x hn hd
  rw [unscaledOperator_apply] at hn ⊢
  rw [hn, hd, normalize_denormalize]

/-- The unscaled target has no larger L² norm. -/
theorem norm_unscaledOperator_apply_le (u : PhysicalH1) : ‖unscaledOperator u‖ ≤ ‖physicalFlatOperator u‖ := by
  rw [unscaledOperator_apply]
  exact (denormalize.norm_compLp_le _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right norm_denormalize_le (norm_nonneg (physicalFlatOperator u)))

/-- The precise bounded reverse bridge has the factor sqrt(2). -/
theorem norm_flatOperator_apply_le_unscaled (u : PhysicalH1) :
    ‖physicalFlatOperator u‖ ≤ Real.sqrt 2 * ‖unscaledOperator u‖ := by
  rw [← normalize_unscaledOperator u]
  exact (normalize.norm_compLp_le _).trans
    (mul_le_mul_of_nonneg_right norm_normalize_le (norm_nonneg (unscaledOperator u)))

theorem unscaled_graph_estimate (u : PhysicalH1) :
    ‖u‖ ≤ ‖physicalValue u‖ + (Real.sqrt 2 / (2 * Real.pi)) * ‖unscaledOperator u‖ := by
  have h := physical_graph_estimate u
  have hn := mul_le_mul_of_nonneg_left (norm_flatOperator_apply_le_unscaled u)
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)
  calc
    ‖u‖ ≤ ‖physicalValue u‖ + (2 * Real.pi)⁻¹ * ‖physicalFlatOperator u‖ := h
    _ ≤ ‖physicalValue u‖ + (2 * Real.pi)⁻¹ * (Real.sqrt 2 * ‖unscaledOperator u‖) :=
      add_le_add le_rfl hn
    _ = _ := by ring

theorem norm_unscaledOperator_le : ‖unscaledOperator‖ ≤ 2 * Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  exact (norm_unscaledOperator_apply_le u).trans
    ((physicalFlatOperator.le_opNorm u).trans (mul_le_mul_of_nonneg_right norm_physicalFlatOperator_le (norm_nonneg u)))

/-- The unscaled operator has the actual coordinate derivative expression on the dense Schwartz core. -/
theorem unscaledOperator_onSchwartz_ae (a : SchwartzMap Base RealForm) :
    unscaledOperator (physicalSchwartz a) =ᵐ[volume]
      (fun x => targetScale (Real.sqrt 2)⁻¹ (realApplyDerivative (fderiv ℝ (fun y => a y) x))) := by
  rw [unscaledOperator_apply]
  filter_upwards [denormalize.coeFn_compLp (physicalFlatOperator (physicalSchwartz a)),
    physicalFlatOperator_onSchwartz_ae a] with x hc hd
  rw [hc, hd]
  rfl

def unscaledGraphMap : PhysicalH1 →L[ℝ] (RealL2 × RealL2) :=
  physicalValue.prod unscaledOperator

theorem unscaledGraph_isClosed : IsClosed (Set.range unscaledGraphMap) := by
  have hc : 0 ≤ 1 + Real.sqrt 2 / (2 * Real.pi) := by positivity
  have ha : AntilipschitzWith ⟨1 + Real.sqrt 2 / (2 * Real.pi), hc⟩ unscaledGraphMap := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro u
    have hv : ‖physicalValue u‖ ≤ ‖unscaledGraphMap u‖ := le_max_left _ _
    have hd : ‖unscaledOperator u‖ ≤ ‖unscaledGraphMap u‖ := le_max_right _ _
    have h := unscaled_graph_estimate u
    change ‖u‖ ≤ (1 + Real.sqrt 2 / (2 * Real.pi)) * ‖unscaledGraphMap u‖
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ Real.sqrt 2 / (2 * Real.pi) by positivity)]
  exact ha.isClosed_range unscaledGraphMap.uniformContinuous

end SU2OneForm
end KnotHolonomy.Dots.Development.SingularAnalysis
