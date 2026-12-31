import KnotHolonomy.ProofExecution20261113.OriginalTheSquareOfOneWeakQuaternionHasItsActualLocalDerivative

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open Set MeasureTheory
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalTheSquareOfOneWeakQuaternionHasItsActualLocalDerivative
  (the_square_of_one_weak_quaternion_has_its_actual_local_derivative)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePositiveSquareControlsBothActualFirstRows

private lemma below_square (a : ℝ) : a ≤ 1 + a ^ 2 := by
  nlinarith [sq_nonneg (a - 1)]

private lemma both_bounds {L : ℝ} (hL : 0 ≤ L) (u v : Quaternion ℝ)
    (hv : ‖v‖ ≤ L * (1 + ‖u‖)) :
    ‖v‖ ≤ 4 * L * (1 + ‖u‖ ^ 2) ∧
      ‖2 * ⟪u, v⟫_ℝ‖ ≤ 4 * L * (1 + ‖u‖ ^ 2) := by
  have hu := below_square ‖u‖
  constructor
  · calc
      ‖v‖ ≤ L * (1 + ‖u‖) := hv
      _ ≤ L * (4 * (1 + ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u‖]) hL
      _ = _ := by ring
  · calc
      ‖2 * ⟪u, v⟫_ℝ‖ = 2 * ‖⟪u, v⟫_ℝ‖ := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (‖u‖ * (L * (1 + ‖u‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (by norm_num)
      _ = L * (2 * ‖u‖ * (1 + ‖u‖)) := by ring
      _ ≤ L * (4 * (1 + ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hL
      _ = _ := by ring

theorem the_same_positive_square_controls_both_actual_first_rows :
∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
    MemLp f 2 (volume.restrict O) →
    (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    ∀ L : ℝ, 0 ≤ L →
      (∀ i, ∀ᵐ z ∂volume.restrict O, ‖g i z‖ ≤ L * (1 + ‖f z‖)) →
      let F := fun z => ‖f z‖ ^ 2
      let G := fun i z => 2 * ⟪f z, g i z⟫_ℝ
      Integrable F (volume.restrict O) ∧
      (∀ i, Integrable (G i) (volume.restrict O) ∧ weakSixLocalDirection O F (G i) i) ∧
      ∀ᵐ z ∂volume.restrict O, 0 ≤ F z ∧ ‖f z‖ ≤ 1 + F z ∧
        ∀ i, ‖g i z‖ ≤ 4 * L * (1 + F z) ∧ ‖G i z‖ ≤ 4 * L * (1 + F z) := by
  intro O hO hOB f g hf hg L hL hbound F G
  obtain ⟨hF, hG⟩ :=
    the_square_of_one_weak_quaternion_has_its_actual_local_derivative O hO hOB f g hf hg
  refine ⟨hF, hG, ?_⟩
  filter_upwards [ae_all_iff.mpr hbound] with z hz
  exact ⟨sq_nonneg ‖f z‖, below_square ‖f z‖, fun i => both_bounds hL (f z) (g i z) (hz i)⟩

private theorem checkedExpected :
  ∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
    MemLp f 2 (volume.restrict O) →
    (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    ∀ L : ℝ, 0 ≤ L →
      (∀ i, ∀ᵐ z ∂volume.restrict O, ‖g i z‖ ≤ L * (1 + ‖f z‖)) →
      let F := fun z => ‖f z‖ ^ 2
      let G := fun i z => 2 * ⟪f z, g i z⟫_ℝ
      Integrable F (volume.restrict O) ∧
      (∀ i, Integrable (G i) (volume.restrict O) ∧ weakSixLocalDirection O F (G i) i) ∧
      ∀ᵐ z ∂volume.restrict O, 0 ≤ F z ∧ ‖f z‖ ≤ 1 + F z ∧
        ∀ i, ‖g i z‖ ≤ 4 * L * (1 + F z) ∧ ‖G i z‖ ≤ 4 * L * (1 + F z) := the_same_positive_square_controls_both_actual_first_rows

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePositiveSquareControlsBothActualFirstRows
