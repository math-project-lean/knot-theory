import KnotHolonomy.ProofExecution20261113.OriginalTheLastConnectedEndSelectsOneRealQuaternionSign

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRealSignKeepsTheWholeRampAwayFromZero

universe u

open KnotHolonomy.ProofExecution20261113.OriginalTheLastConnectedEndSelectsOneRealQuaternionSign

private lemma signed_norm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (v : Quat) :
    ‖ε • v‖ = ‖v‖ := by
  rcases hε with rfl | rfl <;> simp

private lemma ramp_square (v : Quat) {q : ℝ} (hq : q ∈ Icc 0 1) :
    ‖(1 - q) • v + q • (1 : Quat)‖ ^ 2 =
      (1 - q) ^ 2 * ‖v‖ ^ 2 + 2 * q * (1 - q) * v.re + q ^ 2 := by
  have hr : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    Quaternion.inner_def, star_one, mul_one, norm_smul, norm_smul,
    norm_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr,
    abs_of_nonneg hq.1]
  ring

private lemma ramp_floor (v : Quat)
    (hre : -(1 / 8 : ℝ) ≤ v.re) (hmin : 1 / 2 ≤ ‖v‖)
    {q : ℝ} (hq : q ∈ Icc 0 1) :
    5 / 32 ≤ ‖(1 - q) • v + q • (1 : Quat)‖ ^ 2 := by
  have hq0 : 0 ≤ q := hq.1
  have hr : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hs : (1 / 4 : ℝ) ≤ ‖v‖ ^ 2 := by
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hmin 2
  have hcross : 0 ≤ 2 * q * (1 - q) := by positivity
  rw [ramp_square v hq]
  calc
    (5 / 32 : ℝ) ≤ 5 / 32 + 3 / 2 * (q - 1 / 4) ^ 2 :=
      le_add_of_nonneg_right (by positivity)
    _ = (1 - q) ^ 2 * (1 / 4) + 2 * q * (1 - q) * (-(1 / 8)) + q ^ 2 := by
      ring
    _ ≤ (1 - q) ^ 2 * ‖v‖ ^ 2 + 2 * q * (1 - q) * v.re + q ^ 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hre hcross)) le_rfl

private lemma ramp_ceiling (v : Quat)
    (hmax : ‖v‖ ≤ 2) {q : ℝ} (hq : q ∈ Icc 0 1) :
    ‖(1 - q) • v + q • (1 : Quat)‖ ≤ 2 := by
  have hr : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  calc
    ‖(1 - q) • v + q • (1 : Quat)‖ ≤ ‖(1 - q) • v‖ + ‖q • (1 : Quat)‖ :=
      norm_add_le _ _
    _ = (1 - q) * ‖v‖ + q := by
      rw [norm_smul, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hq.1]
    _ ≤ (1 - q) * 2 + q := add_le_add (mul_le_mul_of_nonneg_left hmax hr) le_rfl
    _ ≤ 2 := by linarith [hq.1]

theorem one_real_sign_keeps_the_whole_ramp_away_from_zero :
    ∀ (X : Type u) [TopologicalSpace X] (Y : Set X) (w : X → Quat),
    IsPreconnected Y → ContinuousOn (fun y => (w y).re) Y →
    ∀ (L K : ℝ), 0 < L → 0 ≤ K →
    ∀ (m : ℕ), 48 * (m : ℝ) * K < L ^ 2 / 4 →
    ∀ (c : Fin m → E4) (ρ : Fin m → ℝ) (O : Fin m → Set E4)
      (W : Fin m → E4 → Quat) (B T A : Fin m → Fin 4 → E4 → Quat),
    (∀ i, IsOpen (O i) ∧ ρ i ≤ 1 ∧
      Metric.closedBall (c i) (ρ i) ⊆ O i ∧ ContDiffOn ℝ 1 (W i) (O i)) →
    (∀ i, ∀ z ∈ Metric.closedBall (c i) (ρ i), ‖W i z‖ ≤ 2 ∧
      ∀ j, ‖(L ^ 2) • T i j z‖ ≤ K ∧ ‖(L ^ 2) • A i j z‖ ≤ K ∧
        fderiv ℝ (W i) z (EuclideanSpace.single j (1 : ℝ)) =
          T i j z - B i j z * W i z + W i z * (B i j z + A i j z)) →
    (∀ y ∈ Y, ∃ i, ∃ z ∈ Metric.closedBall (c i) (ρ i),
      (w y).re = (W i z).re) →
    (∀ y ∈ Y, 1 / 2 ≤ ‖w y‖ ∧ ‖w y‖ ≤ 2) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ Y, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε • w y) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro X _inst Y w hY hf L K hL hK m hsmall c ρ O W B T A hreg hrows hlift hnorm
  obtain ⟨ε, hε, hre⟩ :=
    the_last_connected_end_selects_one_real_quaternion_sign
      X Y w hY hf L K hL hK m hsmall c ρ O W B T A hreg hrows hlift
  refine ⟨ε, hε, ?_⟩
  intro y hy q hq
  have hv : 1 / 2 ≤ ‖ε • w y‖ ∧ ‖ε • w y‖ ≤ 2 := by
    rw [signed_norm hε]
    exact hnorm y hy
  exact ⟨ramp_floor _ (hre y hy) hv.1 hq, ramp_ceiling _ hv.2 hq⟩

private theorem checkedExpected :
  ∀ (X : Type u) [TopologicalSpace X] (Y : Set X) (w : X → Quat),
    IsPreconnected Y → ContinuousOn (fun y => (w y).re) Y →
    ∀ (L K : ℝ), 0 < L → 0 ≤ K →
    ∀ (m : ℕ), 48 * (m : ℝ) * K < L ^ 2 / 4 →
    ∀ (c : Fin m → E4) (ρ : Fin m → ℝ) (O : Fin m → Set E4)
      (W : Fin m → E4 → Quat) (B T A : Fin m → Fin 4 → E4 → Quat),
    (∀ i, IsOpen (O i) ∧ ρ i ≤ 1 ∧
      Metric.closedBall (c i) (ρ i) ⊆ O i ∧ ContDiffOn ℝ 1 (W i) (O i)) →
    (∀ i, ∀ z ∈ Metric.closedBall (c i) (ρ i), ‖W i z‖ ≤ 2 ∧
      ∀ j, ‖(L ^ 2) • T i j z‖ ≤ K ∧ ‖(L ^ 2) • A i j z‖ ≤ K ∧
        fderiv ℝ (W i) z (EuclideanSpace.single j (1 : ℝ)) =
          T i j z - B i j z * W i z + W i z * (B i j z + A i j z)) →
    (∀ y ∈ Y, ∃ i, ∃ z ∈ Metric.closedBall (c i) (ρ i),
      (w y).re = (W i z).re) →
    (∀ y ∈ Y, 1 / 2 ≤ ‖w y‖ ∧ ‖w y‖ ≤ 2) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ Y, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε • w y) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := one_real_sign_keeps_the_whole_ramp_away_from_zero.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRealSignKeepsTheWholeRampAwayFromZero
