import P046CompositionCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.Elementwise
open MeasureTheory Filter Set

namespace P046.Composition

@[simp] theorem action_add (r : ℕ) (M N : Mat r) (v : Fibre r) :
    action r (M+N) v = action r M v + action r N v := by
  rw [map_add]
  rfl

@[simp] theorem action_smul (r : ℕ) (c : ℂ) (M : Mat r) (v : Fibre r) :
    action r (c • M) v = c • action r M v := by
  rw [map_smul]
  rfl

theorem action_sum {ι : Type*} (r : ℕ) (S : Finset ι) (M : ι → Mat r) (v : Fibre r) :
    action r (∑ j ∈ S, M j) v = ∑ j ∈ S, action r (M j) v := by
  rw [map_sum]
  simp

theorem frequencyFunctional_single {d : ℕ} (ξ : Point d) (j : Fin d) :
    frequencyFunctional ξ (EuclideanSpace.single j 1) =
      (((2*Real.pi : ℝ) : ℂ)*Complex.I) * (ξ j : ℂ) := by
  change (((2*Real.pi : ℝ) : ℂ)*Complex.I) *
    ((inner ℝ ξ (EuclideanSpace.single j 1) : ℝ) : ℂ) = _
  simp [EuclideanSpace.inner_single_right]

/-- Finite differential principal symbol with the original positive 2πi sign. -/
theorem principal_sum {d r : ℕ} (C : Fin d → Point d → Mat r) (x ξ : Point d) :
    (∑ j, frequencyFunctional ξ (EuclideanSpace.single j 1) • C j x) =
      I07FourierCore.p1dag C x ξ := by
  simp only [frequencyFunctional_single, I07FourierCore.p1dag,
    Finset.smul_sum, smul_smul]

def remainder {d r : ℕ} (C : Fin d → Point d → Mat r) (C₀ : Point d → Mat r)
    (q : Point d → Point d → Mat r) (x ξ : Point d) : Mat r :=
  (∑ j, C j x * fderiv ℝ (fun y => q y ξ) x (EuclideanSpace.single j 1)) +
    C₀ x * q x ξ

/-- The original remainder, with the whole derivative of q and the same C₀. -/
theorem remainder_original {d r : ℕ} (C : Fin d → Point d → Mat r)
    (C₀ : Point d → Mat r) (χ₁ ρ : Point d → ℝ) (x ξ : Point d) :
    remainder C C₀ (I07FourierCore.q C χ₁ ρ) x ξ =
      I07FourierCore.b C C₀ χ₁ ρ x ξ := rfl

def leadingEvaluation {d r : ℕ} (C : Fin d → Point d → Mat r) (x : Point d) :
    (Point d →L[ℝ] Fibre r) →L[ℝ] Fibre r :=
  ∑ j, ((action r (C j x)).restrictScalars ℝ).comp
    (ContinuousLinearMap.apply ℝ (Fibre r) (EuclideanSpace.single j 1))

theorem leadingEvaluation_apply {d r : ℕ} (C : Fin d → Point d → Mat r)
    (x : Point d) (D : Point d →L[ℝ] Fibre r) :
    leadingEvaluation C x D = ∑ j, action r (C j x) (D (EuclideanSpace.single j 1)) := by
  simp [leadingEvaluation]

def differential {d r : ℕ} (C : Fin d → Point d → Mat r) (C₀ : Point d → Mat r)
    (u : Point d → Fibre r) (x : Point d) : Fibre r :=
  leadingEvaluation C x (fderiv ℝ u x) + action r (C₀ x) (u x)

/-- Exact pointwise differential-symbol composition. The exponential
derivative contributes p₁†q, and the full x derivative contributes b. -/
theorem differential_kernel {d r : ℕ} (C : Fin d → Point d → Mat r)
    (C₀ : Point d → Mat r) (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ : Point d) :
    leadingEvaluation C x (kernelDerivative q f x ξ) + action r (C₀ x) (kernel q f x ξ) =
      phase x ξ • action r
        (I07FourierCore.p1dag C x ξ * q x ξ + remainder C C₀ q x ξ) (f ξ) := by
  rw [leadingEvaluation_apply, ← principal_sum]
  simp only [kernelDerivative_apply, kernel, map_smul, map_add,
    Finset.sum_add_distrib, ← Finset.smul_sum, remainder,
    Finset.sum_mul, smul_mul_assoc, action_add, action_sum, action_mul, action_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, map_sum, smul_add]
  exact add_assoc _ _ _

/-- Commuting the finite differential coefficients with the genuine Bochner
integral, after the independently proved differentiation-under-integral step. -/
theorem composition_integral {d r : ℕ} (C : Fin d → Point d → Mat r)
    (C₀ : Point d → Mat r) (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x : Point d)
    (hderiv : HasFDerivAt (Op q f) (∫ ξ, kernelDerivative q f x ξ) x)
    (hq : Integrable (kernel q f x))
    (hd : Integrable (kernelDerivative q f x)) :
    differential C C₀ (Op q f) x =
      Op (fun y ξ => I07FourierCore.p1dag C y ξ * q y ξ + remainder C C₀ q y ξ) f x := by
  unfold differential
  rw [hderiv.fderiv]
  change leadingEvaluation C x (∫ ξ, kernelDerivative q f x ξ) +
    action r (C₀ x) (∫ ξ, kernel q f x ξ) = _
  rw [← (leadingEvaluation C x).integral_comp_comm hd,
    ← (action r (C₀ x)).integral_comp_comm hq,
    ← integral_add ((leadingEvaluation C x).integrable_comp hd)
      ((action r (C₀ x)).integrable_comp hq)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  exact differential_kernel C C₀ q f x ξ

def frequencyMultiplier {d r : ℕ} (ρ : Point d → ℝ) (f : Point d → Fibre r)
    (x : Point d) : Fibre r := ∫ ξ, phase x ξ • ((ρ ξ : ℂ) • f ξ)

/-- The operator formula keeps the spatial cutoff to the left of r(D). -/
theorem composition_formula {d r : ℕ} (C : Fin d → Point d → Mat r)
    (C₀ : Point d → Mat r) (q : Point d → Point d → Mat r)
    (χ₁ ρ : Point d → ℝ) (f : Point d → Fibre r) (x : Point d)
    (hderiv : HasFDerivAt (Op q f) (∫ ξ, kernelDerivative q f x ξ) x)
    (hq : Integrable (kernel q f x))
    (hd : Integrable (kernelDerivative q f x))
    (hprincipal : ∀ ξ, I07FourierCore.p1dag C x ξ * q x ξ =
      ((χ₁ x * ρ ξ : ℝ) : ℂ) • (1 : Mat r))
    (hρ : Integrable (fun ξ => phase x ξ • ((ρ ξ : ℂ) • f ξ)))
    (hb : Integrable (kernel (remainder C C₀ q) f x)) :
    differential C C₀ (Op q f) x =
      (χ₁ x : ℂ) • frequencyMultiplier ρ f x + Op (remainder C C₀ q) f x := by
  rw [composition_integral C C₀ q f x hderiv hq hd]
  have hpoint : (fun ξ => kernel
      (fun y η => I07FourierCore.p1dag C y η * q y η + remainder C C₀ q y η) f x ξ) =
      (fun ξ => (χ₁ x : ℂ) • (phase x ξ • ((ρ ξ : ℂ) • f ξ)) +
        kernel (remainder C C₀ q) f x ξ) := by
    funext ξ
    unfold kernel
    dsimp only
    rw [hprincipal ξ, action_add, action_smul, action_one, smul_add]
    simp only [Complex.ofReal_mul, smul_smul]
    congr 1
    congr 1
    ring
  unfold Op frequencyMultiplier
  have hρ' : Integrable (fun ξ => (χ₁ x : ℂ) •
      (phase x ξ • ((ρ ξ : ℂ) • f ξ))) := hρ.smul (χ₁ x : ℂ)
  rw [hpoint, integral_add hρ' hb, integral_smul]

theorem frequencyMultiplier_original {d r : ℕ} (ρ : Point d → ℝ)
    (u : SchwartzMap (Point d) (Fibre r)) (x : Point d) :
    frequencyMultiplier ρ (I07FourierCore.fourierInput u) x =
      I07FourierCore.Op (fun _ ξ => (ρ ξ : ℂ) • (1 : Mat r)) u x := by
  rw [← Op_original]
  unfold frequencyMultiplier Op kernel
  simp only [action_smul, action_one]

/-- The principal cancellation follows from nonsingularity off zero. At zero
the original cutoff branch is used before the inverse is evaluated. -/
theorem principal_q {d r : ℕ} (C : Fin d → Point d → Mat r)
    (χ₁ ρ : Point d → ℝ) (x : Point d) (hρ0 : ρ 0 = 0)
    (hinv : ∀ ξ : Point d, ξ ≠ 0 → IsUnit (I07FourierCore.p1dag C x ξ).det)
    (ξ : Point d) :
    I07FourierCore.p1dag C x ξ * I07FourierCore.q C χ₁ ρ x ξ =
      ((χ₁ x * ρ ξ : ℝ) : ℂ) • (1 : Mat r) := by
  by_cases hξ : ξ = 0
  · subst ξ
    simp [I07FourierCore.q_of_frequency_cutoff_zero C χ₁ ρ x 0 hρ0, hρ0]
  · rw [I07FourierCore.q_eq_original_formula, mul_smul_comm,
      Matrix.mul_nonsing_inv _ (hinv ξ hξ)]

end P046.Composition
