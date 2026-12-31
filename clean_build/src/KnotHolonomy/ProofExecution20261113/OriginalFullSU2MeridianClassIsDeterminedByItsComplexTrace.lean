import KnotHolonomy.Family.SU2NormalForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Family.SU2NormalForm
open scoped Matrix
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFullSU2MeridianClassIsDeterminedByItsComplexTrace

theorem two_actual_su2_matrices_have_the_same_trace_exactly_when_conjugate :
  ∀ A D : SU2, Matrix.trace (A : CMatrix) = Matrix.trace (D : CMatrix) ↔
    ∃ u : SU2, A = u * D * u⁻¹ := by
  intro A D
  constructor
  · intro h
    have hs : ((A : CMatrix) 0 0).re ^ 2 ≤ 1 := by
      have hn := matrix_first_row_normSq A
      simp only [Complex.normSq_apply] at hn
      nlinarith [sq_nonneg ((A : CMatrix) 0 0).im, sq_nonneg ((A : CMatrix) 0 1).re,
        sq_nonneg ((A : CMatrix) 0 1).im]
    obtain ⟨hl,hu⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hs)
    let θ := Real.arccos ((A : CMatrix) 0 0).re
    have hc : Real.cos θ = ((A : CMatrix) 0 0).re := Real.cos_arccos hl hu
    have hA : (A : CMatrix).trace = (2 * Real.cos θ : ℝ) := by
      rw [Matrix.trace_fin_two, (matrix_bottom_entries A).2, hc]
      apply Complex.ext
      · simp [two_mul]
      · simp
    obtain ⟨P,hP⟩ := exists_diagonalizer A θ hA
    obtain ⟨Q,hQ⟩ := exists_diagonalizer D θ (h.symm.trans hA)
    refine ⟨P * Q⁻¹, ?_⟩
    calc
      A = P * (P⁻¹ * A * P) * P⁻¹ := by simp [mul_assoc]
      _ = P * (Q⁻¹ * D * Q) * P⁻¹ := by rw [hP,hQ]
      _ = _ := by simp [mul_assoc]
  · rintro ⟨u,rfl⟩
    simpa only [inv_inv] using trace_conjugate u⁻¹ D

end KnotHolonomy.ProofExecution20261113.OriginalFullSU2MeridianClassIsDeterminedByItsComplexTrace
