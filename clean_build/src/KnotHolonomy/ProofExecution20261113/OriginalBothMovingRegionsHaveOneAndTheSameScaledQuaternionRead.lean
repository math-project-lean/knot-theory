import KnotHolonomy.ProofExecution20261113.OriginalTheSingleLastRampAlreadyCarriesBothNormalizedStrongRows
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 810000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
open OriginalTheSingleLastRampAlreadyCarriesBothNormalizedStrongRows
open OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales

namespace KnotHolonomy.ProofExecution20261113.OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead

theorem both_moving_regions_have_one_and_the_same_scaled_quaternion_read :
  ∀ (j₀ L j : ℕ → ℕ) (c : ℕ → ℝ), (∀ n, 0 < L n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ))) → Tendsto L atTop atTop →
    ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ (B C T : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (T j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = T i n z - B i n z * W n z + W n z * C i n z) →
    ∀ X : Fin 4 → ℕ → E₄ → Quaternion ℝ,
    (∀ i, StrongReadAt 3 x (fun n z => c n • T i n z)) →
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)) →
      (∀ i, StrongReadAt 3 x (X i)) ∧
      (∀ i, StrongReadAt 3 x (fun n z => c n • X i n z)) ∧
      (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V n z‖ ^ 2) →
    let l := fun n z => ‖V n z‖⁻¹
    let P := fun n z => l n z • V n z
    let α := fun i n z =>
      -((l n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    StrongWithRowsAt 3 x (P ∘ φ) ∧
    (∀ i, StrongReadAt 3 x (α i ∘ φ)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => c (φ n) • α i (φ n) z) := by
  intro j₀ L j c hL hj htop x hx O hO hxO s hs hsO
    B C T W hB hC hT hW hbound hpoint d heq X hcT hdata
    θ global_q q dq V R hmin l P α
  rcases hj with hleft | hramp
  · -- Every summand vanishes on the whole open lift, uniformly in n.
    have hzero (n : ℕ) (z : E₄) (hz : z ∈ O) : q n z = 0 := by
      have hj₁ : (j n : ℝ) + 1 ≤ (j₀ n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (hleft n)
      have hs₁ := (hsO hz).2
      unfold q global_q
      rw [Finset.sum_eq_zero, zero_div]
      intro i _
      apply tailCutoff_zero
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith only [hi, hj₁, hs₁]
    have hd (i : Fin 4) (n : ℕ) (z : E₄) (hz : z ∈ O) : dq i n z = 0 := by
      have hlocal : q n =ᶠ[𝓝 z] (fun _ : E₄ => (0 : ℝ)) := by
        filter_upwards [hO.mem_nhds hz] with y hy
        exact hzero n y hy
      unfold dq
      rw [hlocal.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
      rfl
    have hV (n : ℕ) (z : E₄) (hz : z ∈ O) : V n z = W n z := by
      simp only [V, hzero n z hz, sub_zero, one_smul, zero_smul, add_zero]
    have hR (i : Fin 4) (n : ℕ) (z : E₄) (hz : z ∈ O) : R i n z = T i n z := by
      simp only [R, hzero n z hz, hd i n z hz, sub_zero, one_smul, zero_smul, add_zero]
    -- Work with V and R themselves, so the conclusion uses the original P and α.
    have hVc (n : ℕ) : ContDiffOn ℝ 1 (V n) O := (hW n).congr (hV n)
    have hVb : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖V n z‖ ≤ M := by
      obtain ⟨M, hM, hb⟩ := hbound
      refine ⟨M, hM, ?_⟩
      intro n z hz
      rw [hV n z hz]
      exact hb n z hz
    have hVp : ∀ z ∈ O, CauchySeq (fun n => V n z) := by
      intro z hz
      have e : (fun n => V n z) = (fun n => W n z) := funext fun n => hV n z hz
      rw [e]
      exact hpoint z hz
    have hVe : ∀ᶠ z in 𝓝 x, ∀ n i,
        fderiv ℝ (V n) z (EuclideanSpace.single i (1 : ℝ)) =
          R i n z - B i n z * V n z + V n z * C i n z := by
      filter_upwards [hO.mem_nhds hxO, heq] with z hz he
      intro n i
      have heV : V n =ᶠ[𝓝 z] W n := by
        filter_upwards [hO.mem_nhds hz] with y hy
        exact hV n y hy
      rw [heV.fderiv_eq (𝕜 := ℝ), hR i n z hz, hV n z hz]
      exact he n i
    have hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖V n z‖ := by
      refine ⟨1 / 4, by norm_num, ?_⟩
      filter_upwards [hmin] with z hz
      intro n
      apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (norm_nonneg (V n z))).mp
      exact le_trans (by norm_num : (1 / 4 : ℝ) ^ 2 ≤ 5 / 32) (hz n)
    obtain ⟨hcongr, _⟩ :=
      local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
        3 x hx
    have hread (i : Fin 4) : StrongReadAt 3 x (R i) := by
      refine hcongr (T i) (R i) (hT i) ?_
      filter_upwards [hO.mem_nhds hxO] with z hz
      exact fun n => (hR i n z hz).symm
    have hscaled (i : Fin 4) : StrongReadAt 3 x (fun n z => c n • R i n z) := by
      refine hcongr (fun n z => c n • T i n z) _ (hcT i) ?_
      filter_upwards [hO.mem_nhds hxO] with z hz
      intro n
      rw [hR i n z hz]
    refine ⟨id, strictMono_id, ?_⟩
    exact the_same_normalized_gauge_carries_both_residual_scales
      x hx O hO hxO B C R V hB hC hread hVc hVb hVp hVe hpos c hscaled
  · obtain ⟨hX, hcX, hCX⟩ := hdata hramp
    have ec : c = (fun n => (L n : ℝ)) := funext fun n => (hramp n).2.2
    rw [ec] at hcX hcT ⊢
    exact the_single_last_ramp_already_carries_both_normalized_strong_rows
      j₀ L j hL (fun n => ⟨(hramp n).1, (hramp n).2.1⟩) htop
      x hx O hO hxO s hs hsO B C T W hB hC hT hW hbound hpoint heq
      X hX hcX hcT hCX hmin

private theorem checkedExpected :
  ∀ (j₀ L j : ℕ → ℕ) (c : ℕ → ℝ), (∀ n, 0 < L n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ))) → Tendsto L atTop atTop →
    ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ (B C T : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (T j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = T i n z - B i n z * W n z + W n z * C i n z) →
    ∀ X : Fin 4 → ℕ → E₄ → Quaternion ℝ,
    (∀ i, StrongReadAt 3 x (fun n z => c n • T i n z)) →
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)) →
      (∀ i, StrongReadAt 3 x (X i)) ∧
      (∀ i, StrongReadAt 3 x (fun n z => c n • X i n z)) ∧
      (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ᶠ z in 𝓝 x, ∀ n, 5 / 32 ≤ ‖V n z‖ ^ 2) →
    let l := fun n z => ‖V n z‖⁻¹
    let P := fun n z => l n z • V n z
    let α := fun i n z =>
      -((l n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    StrongWithRowsAt 3 x (P ∘ φ) ∧
    (∀ i, StrongReadAt 3 x (α i ∘ φ)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => c (φ n) • α i (φ n) z) := both_moving_regions_have_one_and_the_same_scaled_quaternion_read

end KnotHolonomy.ProofExecution20261113.OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead
