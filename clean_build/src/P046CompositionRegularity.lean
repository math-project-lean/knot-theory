import P046CompositionCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open MeasureTheory Filter Set FourierTransform
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.Elementwise SchwartzMap

namespace P046.Composition

theorem frequencyFunctional_norm_le {d : ℕ} (ξ : Point d) :
    ‖frequencyFunctional ξ‖ ≤ (2*Real.pi) * ‖ξ‖ := by
  unfold frequencyFunctional
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi), Complex.norm_I, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖Complex.ofRealCLM‖ * ‖innerSL ℝ ξ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖ξ‖ := by rw [Complex.ofRealCLM_norm, innerSL_apply_norm, one_mul]

theorem continuous_frequencyFunctional (d : ℕ) :
    Continuous (frequencyFunctional (d := d)) := by
  apply (continuous_clm_apply (𝕜 := ℝ) (E := Point d) (F := ℂ)).mpr
  intro v
  change Continuous (fun ξ : Point d =>
    (((2*Real.pi : ℝ) : ℂ)*Complex.I) * ((inner ℝ ξ v : ℝ) : ℂ))
  fun_prop

theorem continuous_phase (d : ℕ) : Continuous (fun p : Point d × Point d => phase p.1 p.2) := by
  simp_rw [phase_readback]
  fun_prop

theorem continuous_kernel {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x : Point d)
    (hq : Continuous (q x)) (hf : Continuous f) : Continuous (kernel q f x) := by
  exact ((continuous_phase d).comp (f := fun ξ : Point d => (x, ξ))
    (continuous_const.prodMk continuous_id)).smul
    (((action r).continuous.comp hq).clm_apply hf)

set_option maxHeartbeats 300000 in
theorem continuous_kernelDerivative {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x : Point d) (hq : Continuous (q x))
    (hdq : Continuous (fun ξ => fderiv ℝ (fun y => q y ξ) x)) (hf : Continuous f) :
    Continuous (kernelDerivative q f x) := by
  apply (continuous_clm_apply (𝕜 := ℝ) (E := Point d) (F := Fibre r)).mpr
  intro v
  simp_rw [kernelDerivative_apply]
  have hp : Continuous (fun ξ => phase x ξ) :=
    (continuous_phase d).comp (f := fun ξ : Point d => (x, ξ))
      (continuous_const.prodMk continuous_id)
  have hfreq : Continuous (fun ξ : Point d => frequencyFunctional ξ v) :=
    (continuous_frequencyFunctional d).clm_apply (g := fun _ : Point d => v) continuous_const
  have hqa : Continuous (fun ξ => action r (q x ξ) (f ξ)) :=
    ((action r).continuous.comp hq).clm_apply hf
  have hdqa : Continuous (fun ξ => action r (fderiv ℝ (fun y => q y ξ) x v) (f ξ)) :=
    ((action r).continuous.comp
      (hdq.clm_apply (g := fun _ : Point d => v) continuous_const)).clm_apply hf
  exact hp.smul ((hfreq.smul hqa).add hdqa)

theorem kernel_norm_le {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ : Point d) :
    ‖kernel q f x ξ‖ ≤ ‖action r‖ * ‖q x ξ‖ * ‖f ξ‖ := by
  rw [kernel, norm_smul, phase_norm, one_mul]
  exact (action r).le_opNorm₂ _ _

/-- The frequency factor caused by differentiating the exponential is explicit. -/
theorem kernelDerivative_norm_le {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ : Point d) :
    ‖kernelDerivative q f x ξ‖ ≤
      ‖action r‖ * (‖fderiv ℝ (fun y => q y ξ) x‖ +
        (2*Real.pi) * ‖ξ‖ * ‖q x ξ‖) * ‖f ξ‖ := by
  apply (kernelDerivative q f x ξ).opNorm_le_bound (by positivity)
  intro v
  rw [kernelDerivative_apply, norm_smul, phase_norm, one_mul]
  calc
    _ ≤ ‖frequencyFunctional ξ v • action r (q x ξ) (f ξ)‖ +
        ‖action r (fderiv ℝ (fun y => q y ξ) x v) (f ξ)‖ := norm_add_le _ _
    _ = ‖frequencyFunctional ξ v‖ * ‖action r (q x ξ) (f ξ)‖ +
        ‖action r (fderiv ℝ (fun y => q y ξ) x v) (f ξ)‖ := by rw [norm_smul]
    _ ≤ ((2*Real.pi) * ‖ξ‖ * ‖v‖) * (‖action r‖ * ‖q x ξ‖ * ‖f ξ‖) +
        ‖action r‖ * (‖fderiv ℝ (fun y => q y ξ) x‖ * ‖v‖) * ‖f ξ‖ := by
      apply add_le_add
      · apply mul_le_mul _ ((action r).le_opNorm₂ _ _) (norm_nonneg _) (by positivity)
        exact (frequencyFunctional ξ).le_of_opNorm_le (frequencyFunctional_norm_le ξ) v
      · exact ((action r).le_opNorm₂ _ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((fderiv ℝ (fun y => q y ξ) x).le_opNorm v) (action r).opNorm_nonneg)
            (norm_nonneg _))
    _ = _ := by ring

def derivativeMajorant {d r : ℕ} (C₀ C₁ : ℝ) (f : Point d → Fibre r) (ξ : Point d) : ℝ :=
  ‖action r‖ * (C₁ + (2*Real.pi) * ‖ξ‖ * C₀) * ‖f ξ‖

theorem kernelDerivative_le_majorant {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ : Point d) (C₀ C₁ : ℝ)
    (hq : ‖q x ξ‖ ≤ C₀) (hdq : ‖fderiv ℝ (fun y => q y ξ) x‖ ≤ C₁) :
    ‖kernelDerivative q f x ξ‖ ≤ derivativeMajorant C₀ C₁ f ξ := by
  apply (kernelDerivative_norm_le q f x ξ).trans
  unfold derivativeMajorant
  gcongr

/-- Schwartz decay gives the actual integrable derivative majorant. -/
theorem derivativeMajorant_integrable {d r : ℕ} (C₀ C₁ : ℝ)
    (f : SchwartzMap (Point d) (Fibre r)) : Integrable (derivativeMajorant C₀ C₁ f) := by
  have hi0 : Integrable (fun ξ => ‖f ξ‖) (volume : Measure (Point d)) := f.integrable.norm
  have hi1 : Integrable (fun ξ => ‖ξ‖ * ‖f ξ‖) (volume : Measure (Point d)) := by
    simpa only [pow_one] using f.integrable_pow_mul volume 1
  have hi := (hi0.const_mul (‖action r‖ * C₁)).add
    (hi1.const_mul (‖action r‖ * (2*Real.pi) * C₀))
  apply hi.congr
  exact Eventually.of_forall fun ξ => by dsimp [derivativeMajorant]; ring

theorem kernel_integrable_of_bound {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : SchwartzMap (Point d) (Fibre r)) (x : Point d) (C : ℝ)
    (hq : Continuous (q x)) (hbound : ∀ ξ, ‖q x ξ‖ ≤ C) :
    Integrable (kernel q f x) := by
  apply (f.integrable.norm.const_mul (‖action r‖ * C)).mono'
    (continuous_kernel q f x hq f.continuous).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  exact (kernel_norm_le q f x ξ).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound ξ) (action r).opNorm_nonneg) (norm_nonneg _))

theorem kernelDerivative_integrable_of_bound {d r : ℕ}
    (q : Point d → Point d → Mat r) (f : SchwartzMap (Point d) (Fibre r))
    (x : Point d) (C₀ C₁ : ℝ) (hqcont : Continuous (q x))
    (hdqcont : Continuous (fun ξ => fderiv ℝ (fun y => q y ξ) x))
    (hqbound : ∀ ξ, ‖q x ξ‖ ≤ C₀)
    (hdqbound : ∀ ξ, ‖fderiv ℝ (fun y => q y ξ) x‖ ≤ C₁) :
    Integrable (kernelDerivative q f x) := by
  apply (derivativeMajorant_integrable C₀ C₁ f).mono'
    (continuous_kernelDerivative q f x hqcont hdqcont f.continuous).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => kernelDerivative_le_majorant q f x ξ C₀ C₁
    (hqbound ξ) (hdqbound ξ)

/-- All analytic hypotheses of differentiation under the original integral
are discharged by local finite symbol bounds and the actual Schwartz input. -/
theorem Op_hasFDerivAt_of_symbol_bounds {d r : ℕ}
    (q : Point d → Point d → Mat r) (f : SchwartzMap (Point d) (Fibre r))
    (x : Point d) (U : Set (Point d)) (hU : U ∈ 𝓝 x)
    (hqcont : ∀ y, Continuous (q y))
    (hdqcont : Continuous (fun ξ => fderiv ℝ (fun y => q y ξ) x))
    (C₀ C₁ : ℝ) (hqbound : ∀ y ∈ U, ∀ ξ, ‖q y ξ‖ ≤ C₀)
    (hdqbound : ∀ y ∈ U, ∀ ξ, ‖fderiv ℝ (fun z => q z ξ) y‖ ≤ C₁)
    (hqdiff : ∀ ξ, ∀ y ∈ U, DifferentiableAt ℝ (fun z => q z ξ) y) :
    HasFDerivAt (Op q f) (∫ ξ, kernelDerivative q f x ξ) x := by
  apply Op_hasFDerivAt q f x U hU (derivativeMajorant C₀ C₁ f)
  · exact Eventually.of_forall fun y =>
      (continuous_kernel q f y (hqcont y) f.continuous).aestronglyMeasurable
  · exact kernel_integrable_of_bound q f x C₀ (hqcont x) (hqbound x (mem_of_mem_nhds hU))
  · exact (continuous_kernelDerivative q f x (hqcont x) hdqcont f.continuous).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ y hy => kernelDerivative_le_majorant q f y ξ C₀ C₁
      (hqbound y hy ξ) (hdqbound y hy ξ)
  · exact derivativeMajorant_integrable C₀ C₁ f
  · exact Eventually.of_forall hqdiff

theorem original_fourierInput_eq {d r : ℕ} (u : SchwartzMap (Point d) (Fibre r)) :
    I07FourierCore.fourierInput u = (𝓕 u : SchwartzMap (Point d) (Fibre r)) := by
  funext ξ
  rw [congrFun (SchwartzMap.fourier_coe u) ξ, Real.fourier_eq']
  rfl

/-- The input is precisely the Fourier transform appearing in I07FourierCore.Op. -/
theorem original_Op_hasFDerivAt_of_symbol_bounds {d r : ℕ}
    (q : Point d → Point d → Mat r) (u : SchwartzMap (Point d) (Fibre r))
    (x : Point d) (U : Set (Point d)) (hU : U ∈ 𝓝 x)
    (hqcont : ∀ y, Continuous (q y))
    (hdqcont : Continuous (fun ξ => fderiv ℝ (fun y => q y ξ) x))
    (C₀ C₁ : ℝ) (hqbound : ∀ y ∈ U, ∀ ξ, ‖q y ξ‖ ≤ C₀)
    (hdqbound : ∀ y ∈ U, ∀ ξ, ‖fderiv ℝ (fun z => q z ξ) y‖ ≤ C₁)
    (hqdiff : ∀ ξ, ∀ y ∈ U, DifferentiableAt ℝ (fun z => q z ξ) y) :
    HasFDerivAt (I07FourierCore.Op q u)
      (∫ ξ, kernelDerivative q (I07FourierCore.fourierInput u) x ξ) x := by
  have h := Op_hasFDerivAt_of_symbol_bounds q (𝓕 u) x U hU hqcont hdqcont
    C₀ C₁ hqbound hdqbound hqdiff
  have heq : Op q (𝓕 u : SchwartzMap (Point d) (Fibre r)) = I07FourierCore.Op q u := by
    rw [← original_fourierInput_eq]
    funext y
    exact Op_original q u y
  rw [heq] at h
  simpa only [original_fourierInput_eq] using h

end P046.Composition
