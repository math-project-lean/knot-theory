import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.ExactHilbertBasisBoundedDiagonalMultiplier

universe u v

open Set LinearMap Module Complex Submodule
open scoped _root_.Topology ENNReal InnerProductSpace

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B478:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_COORDINATE_MULTIPLIER_START"

private theorem actual_l2_diagonal (I : Type v) (k : I → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hK : ∀ j : I, ‖k j‖ ≤ C) :
    let L := lp (fun _ : I => ℂ) 2
    ∃ T : L →L[ℂ] L,
      (∀ f : L, ‖T f‖ ≤ C * ‖f‖) ∧ (∀ (f : L) (j : I), T f j = k j * f j) := by
  intro L
  have hPoint (f : L) (j : I) : ‖k j * f j‖ ≤ ‖((C : ℂ) • f) j‖ := by
    change ‖k j * f j‖ ≤ ‖(C : ℂ) * f j‖
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hK j) (norm_nonneg _)
  let diagonal (f : L) : L :=
    ⟨fun j => k j * f j, (lp.memℓp ((C : ℂ) • f)).mono' (hPoint f)⟩
  let linear : L →ₗ[ℂ] L :=
    { toFun := diagonal
      map_add' := by
        intro f g
        apply lp.ext
        funext j
        change k j * (f j + g j) = k j * f j + k j * g j
        exact mul_add _ _ _
      map_smul' := by
        intro a f
        apply lp.ext
        funext j
        change k j * (a * f j) = a * (k j * f j)
        exact mul_left_comm _ _ _ }
  have hNorm (f : L) : ‖linear f‖ ≤ C * ‖f‖ := by
    calc
      _ ≤ ‖(C : ℂ) • f‖ :=
        lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (hPoint f)
      _ = _ := by rw [norm_smul, Complex.norm_of_nonneg hC]
  exact ⟨linear.mkContinuous C hNorm, hNorm, fun _ _ => rfl⟩

run_cmd recordBoundary "ACTUAL_COORDINATE_MULTIPLIER_END"
run_cmd recordBoundary "PUBLIC_EXACT_HILBERT_MULTIPLIER_START"

theorem original_hilbert_exact_bounded_diagonal_multiplier :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (I : Type v) (b : HilbertBasis I ℂ H) (k : I → ℂ) (C : ℝ),
  0 ≤ C → (∀ j : I, ‖k j‖ ≤ C) →
  ∃ A : H →L[ℂ] H,
    ‖A‖ ≤ C ∧
    (∀ (x : H) (j : I), b.repr (A x) j = k j * b.repr x j) ∧
    (∀ j : I, A (b j) = k j • b j) ∧
    (∀ (x : H) (j : I), b.repr (A.adjoint x) j = star (k j) * b.repr x j) ∧
    ∀ B : H →L[ℂ] H,
      (∀ (x : H) (j : I), b.repr (B x) j = k j * b.repr x j) → B = A := by
  classical
  intro H _ _ _ I b k C hC hK
  obtain ⟨T, hTBound, hTValue⟩ := actual_l2_diagonal I k C hC hK
  let A : H →L[ℂ] H :=
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  have hValue (x : H) (j : I) : b.repr (A x) j = k j * b.repr x j := by
    change b.repr (b.repr.symm (T (b.repr x))) j = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hTValue (b.repr x) j
  have hBound : ‖A‖ ≤ C := by
    apply A.opNorm_le_bound hC
    intro x
    change ‖b.repr.symm (T (b.repr x))‖ ≤ C * ‖x‖
    simpa only [LinearIsometryEquiv.norm_map] using hTBound (b.repr x)
  have hBasis (j : I) : A (b j) = k j • b j := by
    apply b.repr.injective
    apply lp.ext
    funext i
    change b.repr (A (b j)) i = b.repr (k j • b j) i
    rw [hValue, map_smul, b.repr_self]
    change k i * lp.single (E := fun _ : I => ℂ) 2 j 1 i = k j * lp.single (E := fun _ : I => ℂ) 2 j 1 i
    by_cases h : i = j
    · subst i
      rfl
    · rw [lp.single_apply_ne (E := fun _ : I => ℂ) 2 j 1 h, mul_zero, mul_zero]
  refine ⟨A, hBound, hValue, hBasis, ?_, ?_⟩
  · intro x j
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hBasis,
      inner_smul_left, b.repr_apply_apply, starRingEnd_apply]
  · intro B hB
    apply ContinuousLinearMap.ext
    intro x
    apply b.repr.injective
    apply lp.ext
    funext j
    exact (hB x j).trans (hValue x j).symm

run_cmd recordBoundary "PUBLIC_EXACT_HILBERT_MULTIPLIER_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ExactHilbertBasisBoundedDiagonalMultiplier
