import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import KnotHolonomy.ProofExecution20261018.Task0302ActualGaussFourValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Anisotropy of the original physical integer Gauss form.
The coordinates use the unchanged target physical basis and the closed four
actual Gauss values. No geometric surface-bound premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261020.Task0304PhysicalGaussAnisotropy
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue

private theorem gauss_self_coordinates
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) (x : TargetSurfaceH1Z m hm) :
    gaussBilinearForm m hm x x =
      -(m : ℤ) * (((targetCarrierIntegralBasis m hm).repr x 0) ^ 2 +
        ((targetCarrierIntegralBasis m hm).repr x 1) ^ 2) -
      (targetCarrierIntegralBasis m hm).repr x 0 *
        (targetCarrierIntegralBasis m hm).repr x 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := actualGaussFour_goal m hm h2
  simp only [gaussBilinearForm, Matrix.toBilin_apply, Fin.sum_univ_two,
    h00, h01, h10, h11]
  ring

private theorem coordinates_eq_zero
    (m : ℕ) (h2 : 2 ≤ m) (a c : ℤ)
    (hq : -(m : ℤ) * (a ^ 2 + c ^ 2) - a * c = 0) : a = 0 ∧ c = 0 := by
  have h2Z : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast h2
  have hm1 : (0 : ℤ) ≤ (m : ℤ) - 1 := by linarith
  have ha_nonneg : (0 : ℤ) ≤ a ^ 2 := sq_nonneg a
  have hc_nonneg : (0 : ℤ) ≤ c ^ 2 := sq_nonneg c
  have hsum_nonneg : (0 : ℤ) ≤ (a + c) ^ 2 := sq_nonneg (a + c)
  have hma := mul_nonneg hm1 ha_nonneg
  have hmc := mul_nonneg hm1 hc_nonneg
  have hsum : a ^ 2 + c ^ 2 ≤ 0 := by
    nlinarith only [hq, hma, hmc, hsum_nonneg]
  have ha2 : a ^ 2 = 0 := by
    nlinarith only [hsum, ha_nonneg, hc_nonneg]
  have hc2 : c ^ 2 = 0 := by
    nlinarith only [hsum, ha_nonneg, hc_nonneg]
  exact ⟨sq_eq_zero_iff.mp ha2, sq_eq_zero_iff.mp hc2⟩

/-- The original physical Gauss form has no nonzero integer isotropic vector. -/
theorem gaussBilinearForm_self_eq_zero_iff
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) (x : TargetSurfaceH1Z m hm) :
    gaussBilinearForm m hm x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    let a : ℤ := (targetCarrierIntegralBasis m hm).repr x 0
    let c : ℤ := (targetCarrierIntegralBasis m hm).repr x 1
    have hq := gauss_self_coordinates m hm h2 x
    rw [hx] at hq
    obtain ⟨ha, hc⟩ := coordinates_eq_zero m h2 a c hq.symm
    apply ((targetCarrierIntegralBasis m hm).ext_elem_iff).2
    intro i
    fin_cases i
    · simpa [a] using ha
    · simpa [c] using hc
  · rintro rfl
    simp

end KnotHolonomy.ProofExecution20261020.Task0304PhysicalGaussAnisotropy
