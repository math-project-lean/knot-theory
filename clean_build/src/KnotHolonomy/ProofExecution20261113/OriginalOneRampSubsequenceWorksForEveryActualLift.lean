import KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedRampHasAllStrongThirdRowsAtBothScales

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
open OriginalTheActualShiftedRampHasAllStrongThirdRowsAtBothScales

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRampSubsequenceWorksForEveryActualLift

theorem one_ramp_subsequence_works_for_every_actual_lift :
  ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n) → Tendsto L atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L (φ n)), θ (t - ((j₀ (φ n) : ℝ) + (i : ℝ)) + 3)) / (L (φ n) : ℝ)
    let q := fun n z => global_q n (s z + (j (φ n) : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ n, ContDiffOn ℝ 1 (q n) O) ∧
    (∀ n, ∀ z ∈ O, q n z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z ∈ O, CauchySeq (fun n => q n z)) ∧
    StrongReadAt 3 x q ∧
    (∀ i, StrongReadAt 3 x (dq i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => (L (φ n) : ℝ) * dq i n z) := by
  intro j₀ L j hL hj htop
  let p := fun n => ((j n : ℝ) - (j₀ n : ℝ)) / (L n : ℝ)
  have hpI : ∀ n, p n ∈ Icc (0 : ℝ) 1 := by
    intro n
    have hlo : (j₀ n : ℝ) ≤ (j n : ℝ) := by exact_mod_cast (hj n).1
    have hhi : (j n : ℝ) < (j₀ n : ℝ) + (L n : ℝ) := by exact_mod_cast (hj n).2
    have hpos : 0 < (L n : ℝ) := by exact_mod_cast hL n
    exact ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le,
      (div_le_one hpos).mpr (by linarith only [hhi])⟩
  obtain ⟨b, _, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).tendsto_subseq (x := p) hpI
  refine ⟨φ, hφ, ?_⟩
  intro x hx O hO hxO s hs hsO
  exact the_actual_shifted_ramp_has_all_strong_third_rows_at_both_scales
    x hx O hO hxO s hs hsO (j₀ ∘ φ) (L ∘ φ) (j ∘ φ)
    (fun n => hL (φ n)) (fun n => hj (φ n))
    (htop.comp hφ.tendsto_atTop) hlim.cauchySeq

private theorem checkedExpected :
  ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n) → Tendsto L atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L (φ n)), θ (t - ((j₀ (φ n) : ℝ) + (i : ℝ)) + 3)) / (L (φ n) : ℝ)
    let q := fun n z => global_q n (s z + (j (φ n) : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ n, ContDiffOn ℝ 1 (q n) O) ∧
    (∀ n, ∀ z ∈ O, q n z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z ∈ O, CauchySeq (fun n => q n z)) ∧
    StrongReadAt 3 x q ∧
    (∀ i, StrongReadAt 3 x (dq i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => (L (φ n) : ℝ) * dq i n z) := one_ramp_subsequence_works_for_every_actual_lift

end KnotHolonomy.ProofExecution20261113.OriginalOneRampSubsequenceWorksForEveryActualLift
