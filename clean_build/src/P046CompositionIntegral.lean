import P046CompositionAlgebra
import P046CompositionRegularity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.Elementwise
open MeasureTheory Filter Set FourierTransform

namespace P046.Composition

theorem principal_kernel_decomposition {d r : ℕ} (C : Fin d → Point d → Mat r)
    (C₀ : Point d → Mat r) (q : Point d → Point d → Mat r)
    (χ₁ ρ : Point d → ℝ) (f : Point d → Fibre r) (x ξ : Point d)
    (hprincipal : I07FourierCore.p1dag C x ξ * q x ξ =
      ((χ₁ x * ρ ξ : ℝ) : ℂ) • (1 : Mat r)) :
    leadingEvaluation C x (kernelDerivative q f x ξ) + action r (C₀ x) (kernel q f x ξ) =
      (χ₁ x : ℂ) • (phase x ξ • ((ρ ξ : ℂ) • f ξ)) +
        kernel (remainder C C₀ q) f x ξ := by
  rw [differential_kernel, hprincipal, action_add, action_smul, action_one, smul_add]
  unfold kernel
  simp only [Complex.ofReal_mul, smul_smul]
  congr 1
  congr 1
  ring

/-- Integrability of the actual remainder follows from the already controlled
q derivative kernel and principal cancellation; it is not added as a premise. -/
theorem remainder_integrable_of_principal {d r : ℕ}
    (C : Fin d → Point d → Mat r) (C₀ : Point d → Mat r)
    (q : Point d → Point d → Mat r) (χ₁ ρ : Point d → ℝ)
    (f : Point d → Fibre r) (x : Point d)
    (hq : Integrable (kernel q f x)) (hd : Integrable (kernelDerivative q f x))
    (hprincipal : ∀ ξ, I07FourierCore.p1dag C x ξ * q x ξ =
      ((χ₁ x * ρ ξ : ℝ) : ℂ) • (1 : Mat r))
    (hρ : Integrable (fun ξ => phase x ξ • ((ρ ξ : ℂ) • f ξ))) :
    Integrable (kernel (remainder C C₀ q) f x) := by
  have hi := (((leadingEvaluation C x).integrable_comp hd).add
    ((action r (C₀ x)).integrable_comp hq)).sub (hρ.smul (χ₁ x : ℂ))
  apply hi.congr
  filter_upwards [] with ξ
  change leadingEvaluation C x (kernelDerivative q f x ξ) +
    action r (C₀ x) (kernel q f x ξ) -
      (χ₁ x : ℂ) • (phase x ξ • ((ρ ξ : ℂ) • f ξ)) = _
  rw [principal_kernel_decomposition C C₀ q χ₁ ρ f x ξ (hprincipal ξ)]
  abel

theorem frequency_kernel_integrable {d r : ℕ} (ρ : Point d → ℝ)
    (hρcont : Continuous ρ) (hρbound : ∀ ξ, |ρ ξ| ≤ 1)
    (f : SchwartzMap (Point d) (Fibre r)) (x : Point d) :
    Integrable (fun ξ => phase x ξ • ((ρ ξ : ℂ) • f ξ)) := by
  have hc : Continuous (fun ξ => phase x ξ • ((ρ ξ : ℂ) • f ξ)) :=
    ((continuous_phase d).comp (continuous_const.prodMk continuous_id)).smul
      ((Complex.continuous_ofReal.comp hρcont).smul f.continuous)
  apply f.integrable.norm.mono' hc.aestronglyMeasurable
  filter_upwards [] with ξ
  rw [norm_smul, norm_smul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hρbound ξ) (norm_nonneg _)).trans_eq (one_mul _)

/-- The original unaltered I07 composition formula is now a consequence of
finite q/dq estimates, nonsingularity, and Schwartz decay. No composition or
remainder-integrability conclusion is assumed. -/
theorem original_q_composition_of_symbol_bounds {d r : ℕ}
    (C : Fin d → Point d → Mat r) (C₀ : Point d → Mat r)
    (χ₁ ρ : Point d → ℝ) (u : SchwartzMap (Point d) (Fibre r))
    (x : Point d) (U : Set (Point d)) (hU : U ∈ 𝓝 x)
    (hρ0 : ρ 0 = 0) (hρcont : Continuous ρ) (hρbound : ∀ ξ, |ρ ξ| ≤ 1)
    (hinv : ∀ ξ : Point d, ξ ≠ 0 → IsUnit (I07FourierCore.p1dag C x ξ).det)
    (hqcont : ∀ y, Continuous (I07FourierCore.q C χ₁ ρ y))
    (hdqcont : Continuous (fun ξ => fderiv ℝ (fun y => I07FourierCore.q C χ₁ ρ y ξ) x))
    (B₀ B₁ : ℝ)
    (hqbound : ∀ y ∈ U, ∀ ξ, ‖I07FourierCore.q C χ₁ ρ y ξ‖ ≤ B₀)
    (hdqbound : ∀ y ∈ U, ∀ ξ,
      ‖fderiv ℝ (fun z => I07FourierCore.q C χ₁ ρ z ξ) y‖ ≤ B₁)
    (hqdiff : ∀ ξ, ∀ y ∈ U, DifferentiableAt ℝ (fun z => I07FourierCore.q C χ₁ ρ z ξ) y) :
    differential C C₀ (I07FourierCore.OpQ C χ₁ ρ u) x =
      (χ₁ x : ℂ) • I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : Mat r)) u x +
        I07FourierCore.OpB C C₀ χ₁ ρ u x := by
  let q := I07FourierCore.q C χ₁ ρ
  let f : SchwartzMap (Point d) (Fibre r) := 𝓕 u
  have hx : x ∈ U := mem_of_mem_nhds hU
  have hderiv := Op_hasFDerivAt_of_symbol_bounds q f x U hU hqcont hdqcont
    B₀ B₁ hqbound hdqbound hqdiff
  have hq := kernel_integrable_of_bound q f x B₀ (hqcont x) (hqbound x hx)
  have hd := kernelDerivative_integrable_of_bound q f x B₀ B₁
    (hqcont x) hdqcont (hqbound x hx) (hdqbound x hx)
  have hprincipal := principal_q C χ₁ ρ x hρ0 hinv
  have hρ := frequency_kernel_integrable ρ hρcont hρbound f x
  have hb := remainder_integrable_of_principal C C₀ q χ₁ ρ f x hq hd hprincipal hρ
  have h := composition_formula C C₀ q χ₁ ρ f x hderiv hq hd hprincipal hρ hb
  have hFourier : I07FourierCore.fourierInput u = (f : Point d → Fibre r) :=
    original_fourierInput_eq u
  have hOp : Op q (f : Point d → Fibre r) = I07FourierCore.OpQ C χ₁ ρ u := by
    rw [← hFourier]
    funext y
    exact Op_original q u y
  have hB : Op (remainder C C₀ q) (f : Point d → Fibre r) x =
      I07FourierCore.OpB C C₀ χ₁ ρ u x := by
    rw [← hFourier, Op_original]
    rfl
  have hR : frequencyMultiplier ρ (f : Point d → Fibre r) x =
      I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : Mat r)) u x := by
    rw [← hFourier, frequencyMultiplier_original]
  rw [hOp, hB, hR] at h
  exact h

end P046.Composition
