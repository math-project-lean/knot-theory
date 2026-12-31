import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

universe u v
namespace KnotHolonomy.ProofExecution20261113.GluingAugmentedGeneric

run_cmd do
  let e ← IO.getStdout
  e.putStrLn "B119:BEGIN:NOT_PASS"
  e.flush

noncomputable def phaseCorrectedRightInverse {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Q : Y →L[ℝ] X) (ell : X →L[ℝ] ℝ) (w : X) : Y →L[ℝ] X :=
  Q - (ell.comp Q).smulRight ((ell w)⁻¹ • w)

noncomputable def augmentedInverse {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Q : Y →L[ℝ] X) (ell : X →L[ℝ] ℝ) (w : X) : (Y × ℝ) →L[ℝ] X :=
  (phaseCorrectedRightInverse Q ell w).comp (ContinuousLinearMap.fst ℝ Y ℝ) +
    (ContinuousLinearMap.snd ℝ Y ℝ).smulRight ((ell w)⁻¹ • w)

run_cmd do
  let e ← IO.getStdout
  e.putStrLn "B119:DATA:NOT_PASS"
  e.flush

theorem data_full_values {X : Type u} {Y : Type v}
    [addX : NormedAddCommGroup X] [spaceX : NormedSpace ℝ X] [completeX : CompleteSpace X]
    [addY : NormedAddCommGroup Y] [spaceY : NormedSpace ℝ Y] [completeY : CompleteSpace Y] :
    (@phaseCorrectedRightInverse X Y addX spaceX completeX addY spaceY completeY =
      fun (Q : Y →L[ℝ] X) (ell : X →L[ℝ] ℝ) (w : X) =>
        Q - (ell.comp Q).smulRight ((ell w)⁻¹ • w)) ∧
    (@augmentedInverse X Y addX spaceX completeX addY spaceY completeY =
      fun (Q : Y →L[ℝ] X) (ell : X →L[ℝ] ℝ) (w : X) =>
        (@phaseCorrectedRightInverse X Y addX spaceX completeX addY spaceY completeY Q ell w).comp
          (ContinuousLinearMap.fst ℝ Y ℝ) +
          (ContinuousLinearMap.snd ℝ Y ℝ).smulRight ((ell w)⁻¹ • w)) := by
  exact ⟨rfl, rfl⟩
theorem gl_augmented_inverse {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (ell : X →L[ℝ] ℝ) (w : X)
    (hLQ : ∀ y : Y, L (Q y) = y) (hLw : L w = 0)
    (hker : ∀ x : X, L x = 0 ↔ ∃ a : ℝ, x = a • w)
    (hell : ell w ≠ 0) :
    ∃ R : Y →L[ℝ] X, ∃ J : (Y × ℝ) →L[ℝ] X,
      (∀ y : Y, R y = Q y - (ell (Q y) / ell w) • w) ∧
      (∀ z : Y × ℝ, J z = R z.1 + (z.2 / ell w) • w) ∧
      (∀ z : Y × ℝ, (L (J z), ell (J z)) = z) ∧
      (∀ x : X, J (L x, ell x) = x) ∧
      ‖J‖ ≤ ‖Q‖ * (1 + ‖w‖ * ‖ell‖ / |ell w|) + ‖w‖ / |ell w| := by
  let R := phaseCorrectedRightInverse Q ell w
  let J := augmentedInverse Q ell w
  have hR (y : Y) : R y = Q y - (ell (Q y) / ell w) • w := by
    simp [R, phaseCorrectedRightInverse, div_eq_mul_inv, smul_smul]
  have hJ (z : Y × ℝ) : J z = R z.1 + (z.2 / ell w) • w := by
    simp [J, augmentedInverse, R, div_eq_mul_inv, smul_smul]
  have hLR (y : Y) : L (R y) = y := by
    rw [hR]
    simp [hLQ, hLw]
  have hER (y : Y) : ell (R y) = 0 := by
    rw [hR]
    simp only [map_sub, map_smul, smul_eq_mul]
    have h : ell (Q y) / ell w * ell w = ell (Q y) := div_mul_cancel₀ _ hell
    rw [h, sub_self]
  refine ⟨R, J, hR, hJ, ?_, ?_, ?_⟩
  · intro z
    apply Prod.ext
    · rw [hJ]
      simp [hLR, hLw]
    · rw [hJ]
      simp only [map_add, map_smul, smul_eq_mul, hER, zero_add]
      exact div_mul_cancel₀ _ hell
  · intro x
    obtain ⟨a, ha⟩ := (hker (x - R (L x))).mp (by simp [hLR])
    have he : ell x = a * ell w := by
      have ht := congrArg ell ha
      simp only [map_sub, hER, sub_zero, map_smul, smul_eq_mul] at ht
      exact ht
    have ha' : ell x / ell w = a := by rw [he, mul_div_cancel_right₀ _ hell]
    rw [hJ, ha']
    have hx : x = a • w + R (L x) := sub_eq_iff_eq_add.mp ha
    simpa [add_comm] using hx.symm
  · have hd : 0 < |ell w| := abs_pos.mpr hell
    have hRbound (y : Y) :
        ‖R y‖ ≤ (‖Q‖ * (1 + ‖w‖ * ‖ell‖ / |ell w|)) * ‖y‖ := by
      have hq := Q.le_opNorm y
      have he : ‖ell (Q y)‖ ≤ ‖ell‖ * (‖Q‖ * ‖y‖) :=
        (ell.le_opNorm (Q y)).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg ell))
      calc
        ‖R y‖ ≤ ‖Q y‖ + ‖(ell (Q y) / ell w) • w‖ := by
          rw [hR]; exact norm_sub_le _ _
        _ = ‖Q y‖ + (‖ell (Q y)‖ / |ell w|) * ‖w‖ := by
          simp only [norm_smul, norm_div, Real.norm_eq_abs]
        _ ≤ ‖Q‖ * ‖y‖ + ((‖ell‖ * (‖Q‖ * ‖y‖)) / |ell w|) * ‖w‖ := by
          gcongr
        _ = (‖Q‖ * (1 + ‖w‖ * ‖ell‖ / |ell w|)) * ‖y‖ := by ring
    apply J.opNorm_le_bound
    · positivity
    · intro z
      have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
      have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
      calc
        ‖J z‖ ≤ ‖R z.1‖ + ‖(z.2 / ell w) • w‖ := by
          rw [hJ]; exact norm_add_le _ _
        _ = ‖R z.1‖ + (‖z.2‖ / |ell w|) * ‖w‖ := by
          simp only [norm_smul, norm_div, Real.norm_eq_abs]
        _ ≤ (‖Q‖ * (1 + ‖w‖ * ‖ell‖ / |ell w|)) * ‖z.1‖ +
            (‖z.2‖ / |ell w|) * ‖w‖ := by gcongr; exact hRbound _
        _ ≤ (‖Q‖ * (1 + ‖w‖ * ‖ell‖ / |ell w|)) * ‖z‖ +
            (‖z‖ / |ell w|) * ‖w‖ := by gcongr
        _ = (‖Q‖ * (1 + ‖w‖ * ‖ell‖ / |ell w|) + ‖w‖ / |ell w|) * ‖z‖ := by ring
run_cmd do
  let e ← IO.getStdout
  e.putStrLn "B119:SOURCE_EOF:NOT_PASS"
  e.flush

end KnotHolonomy.ProofExecution20261113.GluingAugmentedGeneric