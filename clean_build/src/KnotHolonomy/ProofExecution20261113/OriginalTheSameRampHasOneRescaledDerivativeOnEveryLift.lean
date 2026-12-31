import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 800000
open KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
open KnotHolonomy.ProofExecution20261113.OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRampHasOneRescaledDerivativeOnEveryLift

theorem the_same_ramp_has_one_rescaled_derivative_on_every_lift :
  ∀ (j₀ L : ℕ), 0 < L →
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun t : ℝ =>
      (∑ i ∈ Finset.range L, θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    ∀ j : ℕ, j₀ ≤ j → j < j₀ + L →
    ∀ (O : Set E₄) (s : E₄ → ℝ), IsOpen O → ContDiffOn ℝ ∞ s O →
      MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let Q := fun z => q (s z + (j : ℝ) - 3)
      ContDiffOn ℝ ∞ Q O ∧
      ∀ z ∈ O, 0 ≤ Q z ∧ Q z ≤ 1 ∧
        Q z = ((j : ℝ) - (j₀ : ℝ) + θ (s z)) / (L : ℝ) ∧
        (L : ℝ) • fderiv ℝ Q z = fderiv ℝ (θ ∘ s) z := by
  intro j₀ L hL θ q j hj hjL O s hO hs hmap Q
  obtain ⟨_, hq, hb, _, _, hw⟩ :=
    one_smooth_time_ramp_has_all_the_actual_shifted_plateaus j₀ L hL
  have hQ : ContDiffOn ℝ ∞ Q O :=
    hq.fun_comp_contDiffOn ((hs.add contDiffOn_const).sub contDiffOn_const)
  have hread : ∀ z ∈ O, Q z = ((j : ℝ) - (j₀ : ℝ) + θ (s z)) / (L : ℝ) :=
    fun z hz => ((hw j (s z) (hmap hz)).2.2 hj hjL).1
  refine ⟨hQ, ?_⟩
  intro z hz
  have hbound : 0 ≤ Q z ∧ Q z ≤ 1 := hb (s z + (j : ℝ) - 3)
  refine ⟨hbound.1, hbound.2, hread z hz, ?_⟩
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hd : DifferentiableAt ℝ Q z :=
    (hQ.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have he : ((L : ℝ) • Q) =ᶠ[𝓝 z]
      fun w => (j : ℝ) - (j₀ : ℝ) + (θ ∘ s) w := by
    apply Filter.eventually_of_mem (hO.mem_nhds hz)
    intro w hw'
    change (L : ℝ) * Q w = (j : ℝ) - (j₀ : ℝ) + θ (s w)
    rw [hread w hw', mul_comm, div_mul_cancel₀ _ hl.ne']
  calc
    _ = fderiv ℝ ((L : ℝ) • Q) z := (fderiv_const_smul hd (L : ℝ)).symm
    _ = fderiv ℝ (fun w => (j : ℝ) - (j₀ : ℝ) + (θ ∘ s) w) z := he.fderiv_eq
    _ = fderiv ℝ (θ ∘ s) z := fderiv_const_add _

private theorem checkedExpected :
  ∀ (j₀ L : ℕ), 0 < L →
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun t : ℝ =>
      (∑ i ∈ Finset.range L, θ (t - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    ∀ j : ℕ, j₀ ≤ j → j < j₀ + L →
    ∀ (O : Set E₄) (s : E₄ → ℝ), IsOpen O → ContDiffOn ℝ ∞ s O →
      MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let Q := fun z => q (s z + (j : ℝ) - 3)
      ContDiffOn ℝ ∞ Q O ∧
      ∀ z ∈ O, 0 ≤ Q z ∧ Q z ≤ 1 ∧
        Q z = ((j : ℝ) - (j₀ : ℝ) + θ (s z)) / (L : ℝ) ∧
        (L : ℝ) • fderiv ℝ Q z = fderiv ℝ (θ ∘ s) z := the_same_ramp_has_one_rescaled_derivative_on_every_lift

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRampHasOneRescaledDerivativeOnEveryLift
