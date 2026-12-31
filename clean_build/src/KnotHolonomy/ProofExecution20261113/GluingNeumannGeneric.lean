import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace KnotHolonomy.ProofExecution20261113.GluingNeumannGeneric

universe u v

noncomputable def exactRightInverse
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y) (Q : Y →L[ℝ] X)
    (hunit : ‖ContinuousLinearMap.id ℝ Y - L.comp Q‖ < 1) : Y →L[ℝ] X :=
  Q.comp (↑((Units.oneSub (ContinuousLinearMap.id ℝ Y - L.comp Q) hunit)⁻¹) : Y →L[ℝ] Y)

theorem exactRightInverse_full_value
    {X : Type u} {Y : Type v}
    [addX : NormedAddCommGroup X] [spaceX : NormedSpace ℝ X] [completeX : CompleteSpace X]
    [addY : NormedAddCommGroup Y] [spaceY : NormedSpace ℝ Y] [completeY : CompleteSpace Y] :
    (@exactRightInverse X Y addX spaceX completeX addY spaceY completeY) =
      (fun (L : X →L[ℝ] Y) (Q : Y →L[ℝ] X)
        (hunit : ‖ContinuousLinearMap.id ℝ Y - L.comp Q‖ < 1) =>
          Q.comp (↑((Units.oneSub (ContinuousLinearMap.id ℝ Y - L.comp Q) hunit)⁻¹) : Y →L[ℝ] Y)) := rfl

theorem gl_neumann
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (M₀ : ℝ)
    (hM₀ : 0 ≤ M₀) (hQ : ‖Q‖ ≤ M₀)
    (herr : ‖L.comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ (1 / 2 : ℝ))
    (hunit : ‖ContinuousLinearMap.id ℝ Y - L.comp Q‖ < 1) :
    ∃ Qexact : Y →L[ℝ] X,
      Qexact = Q.comp
        (↑((Units.oneSub
          (ContinuousLinearMap.id ℝ Y - L.comp Q) hunit)⁻¹) : Y →L[ℝ] Y) ∧
      (∀ y : Y, L (Qexact y) = y) ∧ ‖Qexact‖ ≤ 2 * M₀ := by
  let t : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - L.comp Q
  let U : (Y →L[ℝ] Y)ˣ := Units.oneSub t hunit
  let S : Y →L[ℝ] Y := ↑(U⁻¹)
  have ht : ‖t‖ ≤ (1 / 2 : ℝ) := by
    dsimp [t]
    rw [norm_sub_rev]
    exact herr
  have hU : (↑U : Y →L[ℝ] Y) = L.comp Q := by
    dsimp [U, t, Units.oneSub]
    rw [ContinuousLinearMap.one_def]
    exact sub_sub_cancel _ _
  have hmul : (L.comp Q) * S = 1 := by
    rw [← hU]
    exact U.mul_inv
  have hright : ∀ y : Y, L (Q (S y)) = y := by
    intro y
    have hy := congrArg (fun A : Y →L[ℝ] Y => A y) hmul
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hy
  have hdenom : (1 / 2 : ℝ) ≤ 1 - ‖t‖ := by linarith
  have hinv : (1 - ‖t‖)⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (a := (1 / 2 : ℝ)) (b := 1 - ‖t‖) (by norm_num) hdenom
    norm_num at h ⊢
    simpa only [one_div] using h
  have hone : ‖(1 : Y →L[ℝ] Y)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Y)
  have hS : ‖S‖ ≤ 2 := by
    have hgeom := tsum_geometric_le_of_norm_lt_one t hunit
    have hSsum : S = ∑' n : ℕ, t ^ n := rfl
    rw [hSsum]
    linarith
  refine ⟨exactRightInverse L Q hunit, rfl, ?_, ?_⟩
  · intro y
    exact hright y
  · change ‖Q.comp S‖ ≤ 2 * M₀
    calc
      ‖Q.comp S‖ ≤ ‖Q‖ * ‖S‖ := Q.opNorm_comp_le S
      _ ≤ M₀ * 2 := mul_le_mul hQ hS (norm_nonneg _) hM₀
      _ = 2 * M₀ := by ring

end KnotHolonomy.ProofExecution20261113.GluingNeumannGeneric
