import KnotHolonomy.P002I02.OriginalAdjointModel
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

/-!
The bracket is the already supplied actual endomorphism commutator on the
unchanged Frobenius adjoint fibre. Its Cartan three-form uses the original
negative-half-trace inner product, without an added Lie or orientation premise.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open scoped ComplexConjugate BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.P002I02
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

universe u
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

theorem originalActualCommutator_skew (A B : AdjointFiber V) :
    actualCommutator V A B = -actualCommutator V B A := by
  apply Subtype.ext
  change _ - _ = -(_ - _)
  abel

theorem originalActualCommutator_jacobi (A B C : AdjointFiber V) :
    actualCommutator V A (actualCommutator V B C) +
      actualCommutator V B (actualCommutator V C A) +
      actualCommutator V C (actualCommutator V A B) = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp [actualCommutator, AdjointFiber.toEnd, ContinuousLinearMap.comp_apply]
  abel

/-- The exact original bounded commutator, with no new coefficient choice. -/
def originalAdjointBracket : AdjointModel →L[ℝ] AdjointModel →L[ℝ] AdjointModel :=
  commutatorContinuous SU2Model

theorem originalAdjointBracket_apply (A B : AdjointModel) :
    originalAdjointBracket A B = actualCommutator SU2Model A B := rfl

theorem originalAdjointBracket_skew (A B : AdjointModel) :
    originalAdjointBracket A B = -originalAdjointBracket B A :=
  originalActualCommutator_skew SU2Model A B

theorem originalAdjointBracket_self (A : AdjointModel) : originalAdjointBracket A A = 0 :=
  actualCommutator_self SU2Model A

theorem originalAdjointBracket_jacobi (A B C : AdjointModel) :
    originalAdjointBracket A (originalAdjointBracket B C) +
      originalAdjointBracket B (originalAdjointBracket C A) +
      originalAdjointBracket C (originalAdjointBracket A B) = 0 :=
  originalActualCommutator_jacobi SU2Model A B C

theorem originalModelMatrixEquiv_bracket (A B : AdjointModel) :
    originalModelMatrixEquiv (originalAdjointBracket A B) =
      ⁅originalModelMatrixEquiv A, originalModelMatrixEquiv B⁆ := by
  apply Subtype.ext
  change originalEndMatrix ((AdjointFiber.toEnd SU2Model A).comp
    (AdjointFiber.toEnd SU2Model B) - (AdjointFiber.toEnd SU2Model B).comp
    (AdjointFiber.toEnd SU2Model A)) = _
  rw [map_sub, originalEndMatrix_comp, originalEndMatrix_comp]
  rfl

theorem originalAdjointBracket_inner_skew (A B C : AdjointModel) :
    inner ℝ (originalAdjointBracket A B) C +
      inner ℝ B (originalAdjointBracket A C) = 0 := by
  have h := SU2HilbertTrace.actual_bracket_skew (originalModelMatrixEquiv A)
    (originalModelMatrixEquiv B) (originalModelMatrixEquiv C)
  rw [← originalModelMatrixEquiv_bracket, ← originalModelMatrixEquiv_bracket] at h
  change inner ℝ (originalModelHilbertIsometry (originalAdjointBracket A B))
      (originalModelHilbertIsometry C) +
      inner ℝ (originalModelHilbertIsometry B)
        (originalModelHilbertIsometry (originalAdjointBracket A C)) = 0 at h
  simpa only [LinearIsometryEquiv.inner_map_map] using h

theorem originalAdjointBracket_inner_invariant (A B C : AdjointModel) :
    inner ℝ (originalAdjointBracket A B) C = inner ℝ A (originalAdjointBracket B C) := by
  have h := originalAdjointBracket_inner_skew B A C
  rw [originalAdjointBracket_skew B A, inner_neg_left] at h
  linarith

theorem originalAdjointBracket_inner_repeat_first (A B : AdjointModel) :
    inner ℝ A (originalAdjointBracket A B) = 0 := by
  have h := originalAdjointBracket_inner_skew A A B
  simpa only [originalAdjointBracket_self, inner_zero_left, zero_add] using h

theorem originalAdjointBracket_inner_repeat_last (A B : AdjointModel) :
    inner ℝ A (originalAdjointBracket B A) = 0 := by
  rw [originalAdjointBracket_skew B A, inner_neg_right,
    originalAdjointBracket_inner_repeat_first, neg_zero]

/-- The literal trilinear negative-half-trace Cartan form. -/
def originalAdjointTriple :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => AdjointModel) ℝ where
  toMultilinearMap := MultilinearMap.mk'
    (fun v : Fin 3 → AdjointModel => inner ℝ (v 0) (originalAdjointBracket (v 1) (v 2)))
    (by
      intro v i a b
      fin_cases i <;> simp [inner_add_left, inner_add_right, map_add])
    (by
      intro v i a b
      fin_cases i <;> simp [inner_smul_left, inner_smul_right, map_smul])
  cont := by fun_prop

theorem originalAdjointTriple_apply (v : Fin 3 → AdjointModel) :
    originalAdjointTriple v = inner ℝ (v 0) (originalAdjointBracket (v 1) (v 2)) := rfl

/-- Canonical orientation form on the original colour space. -/
def originalAdjointOrientationForm : ContinuousAlternatingMap ℝ AdjointModel ℝ (Fin 3) where
  toContinuousMultilinearMap := originalAdjointTriple
  map_eq_zero_of_eq' v i j h hne := by
    change inner ℝ (v 0) (originalAdjointBracket (v 1) (v 2)) = 0
    fin_cases i <;> fin_cases j
    all_goals try exact (hne rfl).elim
    · change v 0 = v 1 at h
      rw [h]
      exact originalAdjointBracket_inner_repeat_first _ _
    · change v 0 = v 2 at h
      rw [h]
      exact originalAdjointBracket_inner_repeat_last _ _
    · change v 1 = v 0 at h
      rw [h]
      exact originalAdjointBracket_inner_repeat_first _ _
    · change v 1 = v 2 at h
      rw [h, originalAdjointBracket_self, inner_zero_right]
    · change v 2 = v 0 at h
      rw [h]
      exact originalAdjointBracket_inner_repeat_last _ _
    · change v 2 = v 1 at h
      rw [h, originalAdjointBracket_self, inner_zero_right]

theorem originalAdjointOrientationForm_apply (v : Fin 3 → AdjointModel) :
    originalAdjointOrientationForm v =
      inner ℝ (v 0) (originalAdjointBracket (v 1) (v 2)) := rfl

theorem originalAdjointBracket_nontrivial :
    ∃ A B : AdjointModel, originalAdjointBracket A B ≠ 0 := by
  let A := originalModelMatrixEquiv.symm ⟨H, H_mem_su2⟩
  let B := originalModelMatrixEquiv.symm ⟨X 1, X_mem_su2 1⟩
  refine ⟨A, B, ?_⟩
  intro h
  have hm := congrArg originalModelMatrixEquiv h
  rw [originalModelMatrixEquiv_bracket, map_zero] at hm
  change ⁅originalModelMatrixEquiv (originalModelMatrixEquiv.symm ⟨H, H_mem_su2⟩),
    originalModelMatrixEquiv (originalModelMatrixEquiv.symm ⟨X 1, X_mem_su2 1⟩)⁆ = 0 at hm
  rw [originalModelMatrixEquiv.apply_symm_apply,
    originalModelMatrixEquiv.apply_symm_apply] at hm
  have he := congrArg (fun M : su2 => (M : Matrix2) 0 1) hm
  change (H * X 1 - X 1 * H) 0 1 = 0 at he
  rw [H_commutator_X] at he
  simp [X] at he

theorem originalAdjointOrientationForm_nonzero : originalAdjointOrientationForm ≠ 0 := by
  obtain ⟨A, B, hab⟩ := originalAdjointBracket_nontrivial
  intro h
  have hv := congrArg (fun f : ContinuousAlternatingMap ℝ AdjointModel ℝ (Fin 3) =>
    f ![originalAdjointBracket A B, A, B]) h
  have hi : inner ℝ (originalAdjointBracket A B) (originalAdjointBracket A B) = 0 := by
    simpa [originalAdjointOrientationForm_apply] using hv
  exact hab (inner_self_eq_zero.mp hi)

theorem originalAdjointOrientationForm_map
    (F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hF : ∀ A B, F (originalAdjointBracket A B) = originalAdjointBracket (F A) (F B))
    (v : Fin 3 → AdjointModel) :
    originalAdjointOrientationForm (fun i => F (v i)) = originalAdjointOrientationForm v := by
  simp only [originalAdjointOrientationForm_apply]
  rw [← hF, F.inner_map_map]

#print axioms originalAdjointBracket_jacobi
#print axioms originalAdjointBracket_inner_invariant
#print axioms originalAdjointOrientationForm_nonzero
#print axioms originalAdjointOrientationForm_map

end KnotHolonomy.P002I02
