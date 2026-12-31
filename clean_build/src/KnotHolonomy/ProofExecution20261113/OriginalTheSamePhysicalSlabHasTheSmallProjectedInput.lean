import KnotHolonomy.ProofExecution20261113.OriginalOneCubicMomentControlsTheTerminalSliceAndTheSameSlab
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped InnerProductSpace Classical
open KnotHolonomy.ProofExecution20261113
open OriginalOneCubicMomentControlsTheTerminalSliceAndTheSameSlab
open Filter MeasureTheory Set WithLp

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSlabHasTheSmallProjectedInput

universe u

theorem the_same_physical_slab_has_the_small_projected_input :
  ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    (a b : ℝ), a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ R C : ℝ × Y → V, AEStronglyMeasurable R ν →
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    (∀ᵐ x ∂μ, ∃ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
      let r := fun j y => d j w y + B j y * w y - w y * A j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let F := fun (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (D j) y - d j (D i) y + D i y * D j y - D j y * D i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ C (t, x) j = F A (ℓ t) 0 j) →
    let W := fun t : ℝ => 1 + t - a
    ∀ (s N c : ℝ) (F : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c →
    IntegrableOn F (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ F t) →
    (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c) ^ 2 * (∫ t in Ioc s (s + 1), F t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖C (t, y)‖ ^ 2 ∂μ) ≤ 2 * F t) →
    let m := ∫ t in Ioc a (N + 1), (W t) ^ 3 * F t
    0 ≤ a → ∀ H₀ : Lp V 2 ν, ∃ R₀ : Lp V 2 ν,
      ⇑R₀ =ᵐ[ν] R ∧ (∀ᵐ p ∂ν, R₀ p 0 = 0) ∧
      (∫ p, W p.1 * ‖R₀ p‖ ^ 2 ∂ν) + (W b) ^ 2 * ‖H₀‖ ^ 2 ≤
        (2 + 4 * (2 * c) ^ 2) * m + (N + 2) ^ 2 * ‖H₀‖ ^ 2 := by
  intro Y _ μ _ a b hab ν V R C hmeas h₀ hC hframes W s N c F has hb hsN hc hF hn hT hbound m ha H₀
  obtain ⟨hR, hz, _, _, _, htotal⟩ :=
    one_cubic_moment_controls_the_terminal_slice_and_the_same_slab
      Y μ a b hab R C hmeas h₀ hC hframes s N c F has hb hsN hc hF hn hT hbound
  let R₀ : Lp V 2 ν := hR.toLp R
  have he : ⇑R₀ =ᵐ[ν] R := hR.coeFn_toLp
  have hz₀ : ∀ᵐ p ∂ν, R₀ p 0 = 0 := by
    filter_upwards [he, hz] with p hp hpz
    rw [hp]
    exact hpz
  have hint : (∫ p, W p.1 * ‖R₀ p‖ ^ 2 ∂ν) =
      ∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [he] with p hp
    rw [hp]
  have hw0 : 0 ≤ W b := by
    change 0 ≤ 1 + b - a
    linarith only [hab]
  have hwN : W b ≤ N + 2 := by
    change 1 + b - a ≤ N + 2
    linarith only [ha, hb.2, hsN]
  refine ⟨R₀, he, hz₀, ?_⟩
  rw [hint]
  exact add_le_add htotal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hwN 2) (sq_nonneg _))

private theorem checkedExpected :
  ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    (a b : ℝ), a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ R C : ℝ × Y → V, AEStronglyMeasurable R ν →
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    (∀ᵐ x ∂μ, ∃ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
      let r := fun j y => d j w y + B j y * w y - w y * A j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let F := fun (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (D j) y - d j (D i) y + D i y * D j y - D j y * D i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ C (t, x) j = F A (ℓ t) 0 j) →
    let W := fun t : ℝ => 1 + t - a
    ∀ (s N c : ℝ) (F : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c →
    IntegrableOn F (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ F t) →
    (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c) ^ 2 * (∫ t in Ioc s (s + 1), F t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖C (t, y)‖ ^ 2 ∂μ) ≤ 2 * F t) →
    let m := ∫ t in Ioc a (N + 1), (W t) ^ 3 * F t
    0 ≤ a → ∀ H₀ : Lp V 2 ν, ∃ R₀ : Lp V 2 ν,
      ⇑R₀ =ᵐ[ν] R ∧ (∀ᵐ p ∂ν, R₀ p 0 = 0) ∧
      (∫ p, W p.1 * ‖R₀ p‖ ^ 2 ∂ν) + (W b) ^ 2 * ‖H₀‖ ^ 2 ≤
        (2 + 4 * (2 * c) ^ 2) * m + (N + 2) ^ 2 * ‖H₀‖ ^ 2 := the_same_physical_slab_has_the_small_projected_input.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSlabHasTheSmallProjectedInput
