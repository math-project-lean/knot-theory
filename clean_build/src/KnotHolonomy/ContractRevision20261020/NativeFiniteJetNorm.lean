import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreGlobalJetL4
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A finite coordinate estimate in the unchanged L2 jet product norm. -/
noncomputable section
set_option autoImplicit false
open scoped ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

theorem nativeFiniteJet_norm_le_sum {I : Type*} [Fintype I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun i _ => norm_nonneg _),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (x i))⟩

theorem nativeFiniteJet_enorm_le_sum {I : Type*} [Fintype I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) :
    ‖x‖ₑ ≤ ∑ i, ‖x i‖ₑ := by
  have h := ENNReal.ofReal_le_ofReal (nativeFiniteJet_norm_le_sum x)
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg (x i)),
    ofReal_norm] using h

end KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm
