import KnotHolonomy.ContractRevision20261029.ContinuousWeakFTC
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Finite rectangle Stokes for a continuous one-form and continuous weak curl.
The original coefficients are never differentiated classically. Product tests,
Fubini, and the proved continuous weak FTC produce the actual boundary values. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangle
open KnotHolonomy.ContractRevision20261029.ContinuousWeakFTC

private theorem weighted_fiber_continuous
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (β : ℝ → ℝ) (hβ : Continuous β) (hcβ : HasCompactSupport β) :
    Continuous (fun x => ∫ y, f (x,y) * β y) := by
  have heq : (fun x => ∫ y, f (x,y) * β y) =
      (fun x => ∫ y in tsupport β, f (x,y) * β y) := by
    funext x
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
  rw [heq]
  exact continuous_parametric_integral_of_continuous
    (hf.mul (hβ.comp continuous_snd)) hcβ.isCompact

private theorem weighted_fiber_integrable
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (β : ℝ → ℝ) (hβ : Continuous β) (hcβ : HasCompactSupport β) (x : ℝ) :
    Integrable (fun y => f (x,y) * β y) :=
  ((hf.comp (continuous_const.prodMk continuous_id)).mul hβ).integrable_of_hasCompactSupport
    hcβ.mul_left

private theorem weighted_product_integrable
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hcα : HasCompactSupport α) (hcβ : HasCompactSupport β) :
    Integrable (fun p : ℝ × ℝ => f p * (α p.1 * β p.2)) := by
  apply (hf.mul ((hα.comp continuous_fst).mul (hβ.comp continuous_snd))).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hcα.isCompact.prod hcβ.isCompact)
  intro p hp
  by_cases hx : p.1 ∈ tsupport α
  · have hy : p.2 ∉ tsupport β := fun h => hp ⟨hx,h⟩
    simp [image_eq_zero_of_notMem_tsupport hy]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem weighted_product_fubini
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hcα : HasCompactSupport α) (hcβ : HasCompactSupport β) :
    (∫ p : ℝ × ℝ, f p * (α p.1 * β p.2)) =
      ∫ x, (∫ y, f (x,y) * β y) * α x := by
  have hi := weighted_product_integrable f hf α β hα hβ hcα hcβ
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  calc
    (∫ y, f (x,y) * (α x * β y)) = ∫ y, (f (x,y) * β y) * α x := by
      congr 1
      funext y
      ring
    _ = _ := integral_mul_const _ _

private theorem weighted_strip_integrable
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (β : ℝ → ℝ) (hβ : Continuous β) (hcβ : HasCompactSupport β) (x₀ x₁ : ℝ) :
    Integrable (fun p : ℝ × ℝ => f p * β p.2)
      ((volume.restrict (uIoc x₀ x₁)).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have hi : IntegrableOn (fun p : ℝ × ℝ => f p * β p.2)
      (uIcc x₀ x₁ ×ˢ tsupport β) :=
    (hf.mul (hβ.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod hcβ.isCompact)
  apply hi.of_forall_sdiff_eq_zero (measurableSet_uIoc.prod MeasurableSet.univ)
  intro p hp
  have hy : p.2 ∉ tsupport β :=
    fun h => hp.2 ⟨uIoc_subset_uIcc hp.1.1,h⟩
  simp [image_eq_zero_of_notMem_tsupport hy]

private theorem weighted_interval_swap
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (β : ℝ → ℝ) (hβ : Continuous β) (hcβ : HasCompactSupport β) (x₀ x₁ : ℝ) :
    (∫ x in x₀..x₁, ∫ y, f (x,y) * β y) =
      ∫ y, (∫ x in x₀..x₁, f (x,y)) * β y := by
  rw [intervalIntegral_integral_swap (weighted_strip_integrable f hf β hβ hcβ x₀ x₁)]
  simp_rw [intervalIntegral.integral_mul_const]

/-- Product weak tests give a genuine finite-rectangle boundary formula.
All four sides use values of the original continuous coefficients.
The hypotheses are only continuity and the weak curl equation. -/
theorem rectangle_stokes_of_product_tests
    (a b c : ℝ × ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hweak : ∀ α β : ℝ → ℝ,
      ContDiff ℝ ∞ α → HasCompactSupport α →
      ContDiff ℝ ∞ β → HasCompactSupport β →
      (∫ p : ℝ × ℝ, c p * (α p.1 * β p.2)) +
      (∫ p : ℝ × ℝ, b p * (deriv α p.1 * β p.2)) -
      (∫ p : ℝ × ℝ, a p * (α p.1 * deriv β p.2)) = 0)
    (x₀ x₁ y₀ y₁ : ℝ) :
    (∫ y in y₀..y₁, ∫ x in x₀..x₁, c (x,y)) =
      (∫ y in y₀..y₁, b (x₁,y) - b (x₀,y)) -
      (∫ x in x₀..x₁, a (x,y₁) - a (x,y₀)) := by
  let A : ℝ → ℝ := fun y => ∫ x in x₀..x₁, a (x,y)
  let C : ℝ → ℝ := fun y => ∫ x in x₀..x₁, c (x,y)
  let B : ℝ → ℝ := fun y => b (x₁,y) - b (x₀,y)
  have hA : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x : ℝ => a (x,y)) (ha.comp continuous_swap) _ _
  have hC : Continuous C :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x : ℝ => c (x,y)) (hc.comp continuous_swap) _ _
  have hB : Continuous B := (hb.comp (continuous_const.prodMk continuous_id)).sub
    (hb.comp (continuous_const.prodMk continuous_id))
  have hAw : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      (∫ y, A y * deriv β y) = -(∫ y, (B y-C y) * β y) := by
    intro β hβ hcβ
    have hβd : Continuous (deriv β) := hβ.continuous_deriv (by simp)
    have hcβd : HasCompactSupport (deriv β) := hcβ.deriv
    let F : ℝ → ℝ := fun x => ∫ y, b (x,y) * β y
    let G : ℝ → ℝ := fun x => ∫ y, c (x,y) * β y
    let H : ℝ → ℝ := fun x => ∫ y, a (x,y) * deriv β y
    have hF : Continuous F := weighted_fiber_continuous b hb β hβ.continuous hcβ
    have hG : Continuous G := weighted_fiber_continuous c hc β hβ.continuous hcβ
    have hH : Continuous H := weighted_fiber_continuous a ha (deriv β) hβd hcβd
    have hwF : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
        (∫ x, F x * deriv α x) = -(∫ x, (G x-H x) * α x) := by
      intro α hα hcα
      have hαd : Continuous (deriv α) := hα.continuous_deriv (by simp)
      have h := hweak α β hα hcα hβ hcβ
      rw [weighted_product_fubini c hc α β hα.continuous hβ.continuous hcα hcβ,
        weighted_product_fubini b hb (deriv α) β hαd hβ.continuous hcα.deriv hcβ,
        weighted_product_fubini a ha α (deriv β) hα.continuous hβd hcα hcβd] at h
      have hiG : Integrable (fun x => G x * α x) :=
        (hG.mul hα.continuous).integrable_of_hasCompactSupport hcα.mul_left
      have hiH : Integrable (fun x => H x * α x) :=
        (hH.mul hα.continuous).integrable_of_hasCompactSupport hcα.mul_left
      simp_rw [sub_mul]
      rw [integral_sub hiG hiH]
      change (∫ x, G x * α x) + (∫ x, F x * deriv α x) - (∫ x, H x * α x) = 0 at h
      linarith
    have hFTC := intervalIntegral_eq_sub_of_continuous_weak_deriv F (fun x => G x-H x)
      hF (hG.sub hH) hwF x₀ x₁
    rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hH.intervalIntegrable _ _)] at hFTC
    have hswapG : (∫ x in x₀..x₁, G x) = ∫ y, C y * β y :=
      weighted_interval_swap c hc β hβ.continuous hcβ x₀ x₁
    have hswapH : (∫ x in x₀..x₁, H x) = ∫ y, A y * deriv β y :=
      weighted_interval_swap a ha (deriv β) hβd hcβd x₀ x₁
    have hboundary : F x₁-F x₀ = ∫ y, B y * β y := by
      dsimp only [F, B]
      simp_rw [sub_mul]
      exact (integral_sub
        (weighted_fiber_integrable b hb β hβ.continuous hcβ x₁)
        (weighted_fiber_integrable b hb β hβ.continuous hcβ x₀)).symm
    rw [hswapG, hswapH, hboundary] at hFTC
    have hiB : Integrable (fun y => B y * β y) :=
      (hB.mul hβ.continuous).integrable_of_hasCompactSupport hcβ.mul_left
    have hiC : Integrable (fun y => C y * β y) :=
      (hC.mul hβ.continuous).integrable_of_hasCompactSupport hcβ.mul_left
    simp_rw [sub_mul]
    rw [integral_sub hiB hiC]
    linarith
  have hFTC := intervalIntegral_eq_sub_of_continuous_weak_deriv A (fun y => B y-C y)
    hA (hB.sub hC) hAw y₀ y₁
  rw [intervalIntegral.integral_sub (hB.intervalIntegrable _ _) (hC.intervalIntegrable _ _)] at hFTC
  have hboundary : A y₁-A y₀ = ∫ x in x₀..x₁, a (x,y₁)-a (x,y₀) := by
    dsimp only [A]
    exact (intervalIntegral.integral_sub
      ((ha.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((ha.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
  rw [hboundary] at hFTC
  change (∫ y in y₀..y₁, C y) = (∫ y in y₀..y₁, B y) - _
  linarith

#print axioms rectangle_stokes_of_product_tests

end KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangle
end
