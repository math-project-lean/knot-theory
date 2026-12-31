import KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAlgebra

noncomputable section
open Function
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeSlotCorrection

open OriginalASDRegularSourcePRO002HigherHodgeAlgebra
open private update_append_left update_append_right from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The same arbitrary-rank slot correction splits into the unchanged prefix
slots and the last two tensor slots. No permutation of derivative order occurs. -/
theorem same_full_slot_correction_splits_at_the_last_two_slots
    (p : ℕ) (w : Fin 4 → Fin 4 → ℝ)
    (T : (Fin (p + 2) → Fin 4) → V) (β : Fin p → Fin 4) (i j : Fin 4) :
    (∑ r : Fin (p + 2), ∑ l : Fin 4,
      w (Fin.append β ![i,j] r) l • T (Function.update (Fin.append β ![i,j]) r l)) =
      (∑ r : Fin p, ∑ l : Fin 4,
        w (β r) l • T (Fin.append (Function.update β r l) ![i,j])) +
      twoSlotAction w (fun k l => T (Fin.append β ![k,l])) i j := by
  classical
  have hzero (l : Fin 4) : Function.update ![i,j] (0 : Fin 2) l = ![l,j] := by
    funext k
    fin_cases k <;> simp
  have hone (l : Fin 4) : Function.update ![i,j] (1 : Fin 2) l = ![i,l] := by
    funext k
    fin_cases k <;> simp
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, update_append_left, update_append_right,
    Fin.sum_univ_two, hzero, hone, Matrix.cons_val_zero, Matrix.cons_val_one, twoSlotAction]

theorem same_new_derivative_prefix_keeps_the_two_final_slots
    {W : Type*} (p : ℕ) (a : W) (β : Fin p → W) (y : Fin 2 → W) :
    (Fin.cons a (Fin.append β y) : Fin ((p + 2) + 1) → W) =
      Fin.append (Fin.cons a β) y := by
  simpa only [Function.comp_def, Fin.cast_eq_self] using (Fin.append_cons a β y).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeSlotCorrection
