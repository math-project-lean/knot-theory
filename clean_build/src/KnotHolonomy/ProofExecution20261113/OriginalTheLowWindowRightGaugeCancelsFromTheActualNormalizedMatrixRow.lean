import KnotHolonomy.ProofExecution20261113.OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead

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
local notation "E4" => EuclideanSpace ℝ (Fin 4)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLowWindowRightGaugeCancelsFromTheActualNormalizedMatrixRow

private theorem norm_right_unit (x u : Quaternion ℝ) (hu : ‖u‖ = 1) :
    ‖x * u‖ = ‖x‖ := by
  rw [norm_mul, hu, mul_one]

private theorem inner_right_unit (x y u : Quaternion ℝ) (hu : ‖u‖ = 1) :
    ⟪x * u, y * u⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
    ← add_mul, norm_right_unit _ u hu, norm_right_unit x u hu, norm_right_unit y u hu]

private theorem normalized_right_unit (x y u : Quaternion ℝ) (hu : ‖u‖ = 1) :
    let P := fun v : Quaternion ℝ => ‖v‖⁻¹ • v
    let A := fun v r : Quaternion ℝ =>
      -((‖v‖⁻¹ • (r - ⟪P v, r⟫_ℝ • P v)) * star (P v))
    A (x * u) (y * u) = A x y := by
  intro P A
  have hP : P (x * u) = P x * u := by
    unfold P
    rw [norm_right_unit x u hu, smul_mul_assoc]
  have hstar : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu, one_mul,
      Quaternion.coe_one]
  unfold A
  rw [hP, norm_right_unit x u hu, inner_right_unit _ _ u hu,
    ← smul_mul_assoc, ← sub_mul, ← smul_mul_assoc, star_mul,
    ← mul_assoc, mul_assoc _ u (star u), hstar, mul_one]

theorem the_low_window_right_gauge_cancels_from_the_actual_normalized_matrix_row :
  ∀ (U : Set E4), IsOpen U →
    ∀ (j₀ len j : ℕ → ℕ) (s : E4 → ℝ),
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let global_q := fun (n : ℕ) (t : ℝ) =>
        (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
      let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
      let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
      ∀ (w Y : ℕ → E4 → Quaternion ℝ)
        (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (pert : Fin 4 → ℕ → E4 → Quaternion ℝ),
      (∀ n z, z ∈ U → ‖Y n z‖ = 1) →
      (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
      let raw := fun n z => w n z * (Y n z)⁻¹
      let R := fun i n z => r' n i z * (Y n z)⁻¹
      let V := fun n z (W : Quaternion ℝ) => (1 - q n z) • W + q n z • (1 : Quaternion ℝ)
      let D := fun i n z (W r : Quaternion ℝ) =>
        (1 - q n z) • r - q n z • pert i n z + dq i n z • (1 - W)
      let P := fun v : Quaternion ℝ => ‖v‖⁻¹ • v
      let A := fun i n z (W r : Quaternion ℝ) =>
        (let v := V n z W;
         let d := D i n z W r;
         -((‖v‖⁻¹ • (d - ⟪P v, d⟫_ℝ • P v)) * star (P v)));
      ∀ n z, z ∈ U → ‖raw n z‖ = ‖w n z‖ ∧
        ‖V n z (raw n z)‖ = ‖V n z (w n z)‖ ∧
        ∀ i, A i n z (raw n z) (R i n z) = A i n z (w n z) (r' n i z) := by
  intro U hU j₀ len j s hs θ global_q q dq w Y r' pert hunit hhigh raw R V D P A n z hz
  have hu : ‖(Y n z)⁻¹‖ = 1 := by rw [norm_inv, hunit n z hz, inv_one]
  have hw : ‖raw n z‖ = ‖w n z‖ := norm_right_unit _ _ hu
  refine ⟨hw, ?_⟩
  rcases lt_or_ge (j n) (j₀ n) with hlow | hge
  · have hzero (y : E4) (hy : y ∈ U) : q n y = 0 := by
      have hj₁ : (j n : ℝ) + 1 ≤ (j₀ n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlow
      have hs₁ := (hs hy).2
      unfold q global_q
      rw [Finset.sum_eq_zero, zero_div]
      intro i _
      apply tailCutoff_zero
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith only [hi, hj₁, hs₁]
    have hd (i : Fin 4) : dq i n z = 0 := by
      have hlocal : q n =ᶠ[𝓝 z] (fun _ : E4 => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact hzero y hy
      unfold dq
      rw [hlocal.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
      rfl
    have hV (W : Quaternion ℝ) : V n z W = W := by
      simp only [V, hzero z hz, sub_zero, one_smul, zero_smul, add_zero]
    have hD (i : Fin 4) (W r : Quaternion ℝ) : D i n z W r = r := by
      simp only [D, hzero z hz, hd i, sub_zero, one_smul, zero_smul, add_zero]
    constructor
    · rw [hV, hV, hw]
    · intro i
      simp only [A, hV, hD]
      exact normalized_right_unit (w n z) (r' n i z) _ hu
  · have hraw : raw n z = w n z := by
      rw [show raw n z = w n z * (Y n z)⁻¹ from rfl, hhigh n hge z hz, inv_one, mul_one]
    rw [hraw]
    refine ⟨rfl, ?_⟩
    intro i
    unfold R
    rw [hhigh n hge z hz, inv_one, mul_one]

private theorem checkedExpected :
  ∀ (U : Set E4), IsOpen U →
    ∀ (j₀ len j : ℕ → ℕ) (s : E4 → ℝ),
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let global_q := fun (n : ℕ) (t : ℝ) =>
        (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
      let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
      let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
      ∀ (w Y : ℕ → E4 → Quaternion ℝ)
        (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (pert : Fin 4 → ℕ → E4 → Quaternion ℝ),
      (∀ n z, z ∈ U → ‖Y n z‖ = 1) →
      (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
      let raw := fun n z => w n z * (Y n z)⁻¹
      let R := fun i n z => r' n i z * (Y n z)⁻¹
      let V := fun n z (W : Quaternion ℝ) => (1 - q n z) • W + q n z • (1 : Quaternion ℝ)
      let D := fun i n z (W r : Quaternion ℝ) =>
        (1 - q n z) • r - q n z • pert i n z + dq i n z • (1 - W)
      let P := fun v : Quaternion ℝ => ‖v‖⁻¹ • v
      let A := fun i n z (W r : Quaternion ℝ) =>
        (let v := V n z W;
         let d := D i n z W r;
         -((‖v‖⁻¹ • (d - ⟪P v, d⟫_ℝ • P v)) * star (P v)));
      ∀ n z, z ∈ U → ‖raw n z‖ = ‖w n z‖ ∧
        ‖V n z (raw n z)‖ = ‖V n z (w n z)‖ ∧
        ∀ i, A i n z (raw n z) (R i n z) = A i n z (w n z) (r' n i z) := the_low_window_right_gauge_cancels_from_the_actual_normalized_matrix_row

end KnotHolonomy.ProofExecution20261113.OriginalTheLowWindowRightGaugeCancelsFromTheActualNormalizedMatrixRow
