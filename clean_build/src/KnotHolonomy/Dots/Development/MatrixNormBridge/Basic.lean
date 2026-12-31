import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Explicit elementwise/operator norm bridge for the actual complex 2 by 2 matrices

The two type tags below retain literally the same matrix entries and algebraic operations,
but carry different explicitly selected norms. `OperatorMatrix` uses the maximum row-sum
norm from `Matrix.Norms.Operator`, exactly the convention in the frozen local CS module.
It is not the Euclidean/spectral operator norm.
-/

noncomputable section

namespace KnotHolonomy.Dots.Development.MatrixNormBridge

/-- A type tag fixing the actual elementwise matrix norm. -/
def ElementwiseMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- A type tag fixing the actual maximum row-sum operator matrix norm. -/
def OperatorMatrix := Matrix (Fin 2) (Fin 2) ℂ

@[instance_reducible] instance elementwiseMul : Mul ElementwiseMatrix := inferInstanceAs (Mul (Matrix (Fin 2) (Fin 2) ℂ))
@[instance_reducible] instance elementwiseOne : One ElementwiseMatrix := inferInstanceAs (One (Matrix (Fin 2) (Fin 2) ℂ))
@[instance_reducible] instance elementwiseNormedAddCommGroup : NormedAddCommGroup ElementwiseMatrix := Matrix.normedAddCommGroup
@[instance_reducible] instance elementwiseModule : Module ℝ ElementwiseMatrix := inferInstanceAs (Module ℝ (Matrix (Fin 2) (Fin 2) ℂ))
@[instance_reducible] instance elementwiseNormedSpace : NormedSpace ℝ ElementwiseMatrix := Matrix.normedSpace
instance elementwiseIsBoundedSMul : IsBoundedSMul ℝ ElementwiseMatrix := Matrix.isBoundedSMul

@[instance_reducible] instance operatorNormedRing : NormedRing OperatorMatrix := Matrix.linftyOpNormedRing
@[instance_reducible] instance operatorNormedAlgebra : NormedAlgebra ℝ OperatorMatrix := Matrix.linftyOpNormedAlgebra

/-- Tag an unchanged matrix with its elementwise norm. -/
def asElementwise (M : Matrix (Fin 2) (Fin 2) ℂ) : ElementwiseMatrix := M

/-- Tag an unchanged matrix with the local-CS operator norm. -/
def asOperator (M : Matrix (Fin 2) (Fin 2) ℂ) : OperatorMatrix := M

/-- Forget the norm tag without changing any entry. -/
def ElementwiseMatrix.toMatrix (M : ElementwiseMatrix) : Matrix (Fin 2) (Fin 2) ℂ := M

/-- Forget the norm tag without changing any entry. -/
def OperatorMatrix.toMatrix (M : OperatorMatrix) : Matrix (Fin 2) (Fin 2) ℂ := M

/-- The algebraic identity between the two norm incarnations. -/
def matrixLinearEquiv : ElementwiseMatrix ≃ₗ[ℝ] OperatorMatrix where
  toFun M := M
  invFun M := M
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem matrixLinearEquiv_entries (M : ElementwiseMatrix) :
    (matrixLinearEquiv M).toMatrix = M.toMatrix := rfl

@[simp] theorem matrixLinearEquiv_mul (M N : ElementwiseMatrix) :
    matrixLinearEquiv (M * N) = matrixLinearEquiv M * matrixLinearEquiv N := rfl

@[simp] theorem matrixLinearEquiv_one : matrixLinearEquiv 1 = 1 := rfl

/-- The explicit elementwise norm is the maximum of the four entry norms. -/
theorem elementwise_norm_formula (M : ElementwiseMatrix) :
    ‖M‖ = max (max ‖M.toMatrix 0 0‖ ‖M.toMatrix 0 1‖)
      (max ‖M.toMatrix 1 0‖ ‖M.toMatrix 1 1‖) := by
  have h := Matrix.norm_eq_sup_sup_nnnorm M.toMatrix
  change ‖M‖ = _ at h
  rw [h]
  simp [Finset.univ_fin2, NNReal.coe_max]

/-- The explicit local-CS norm is the maximum absolute row sum. -/
theorem operator_norm_formula (M : OperatorMatrix) :
    ‖M‖ = max (‖M.toMatrix 0 0‖ + ‖M.toMatrix 0 1‖)
      (‖M.toMatrix 1 0‖ + ‖M.toMatrix 1 1‖) := by
  have h := Matrix.linfty_opNorm_def M.toMatrix
  change ‖M‖ = _ at h
  rw [h]
  simp [Finset.univ_fin2, NNReal.coe_max]

/-- The identity to the operator incarnation has explicit bound 2. -/
theorem operator_norm_le_two_elementwise (M : ElementwiseMatrix) :
    ‖matrixLinearEquiv M‖ ≤ 2 * ‖M‖ := by
  rw [operator_norm_formula, elementwise_norm_formula]
  change max (‖M.toMatrix 0 0‖ + ‖M.toMatrix 0 1‖)
    (‖M.toMatrix 1 0‖ + ‖M.toMatrix 1 1‖) ≤ _
  rw [two_mul]
  apply max_le
  · exact add_le_add
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact add_le_add
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The inverse identity is norm-decreasing. -/
theorem elementwise_norm_le_operator (M : OperatorMatrix) :
    ‖matrixLinearEquiv.symm M‖ ≤ ‖M‖ := by
  rw [elementwise_norm_formula, operator_norm_formula]
  change max (max ‖M.toMatrix 0 0‖ ‖M.toMatrix 0 1‖)
    (max ‖M.toMatrix 1 0‖ ‖M.toMatrix 1 1‖) ≤ _
  apply max_le
  · exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (le_max_left _ _)
  · exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (le_max_right _ _)

/-- The entrywise identity as a bounded map, proved with the explicit constant 2. -/
def toOperatorCLM : ElementwiseMatrix →L[ℝ] OperatorMatrix :=
  matrixLinearEquiv.toLinearMap.mkContinuous 2 operator_norm_le_two_elementwise

/-- The inverse entrywise identity as a bounded map, with explicit constant 1. -/
def toElementwiseCLM : OperatorMatrix →L[ℝ] ElementwiseMatrix :=
  matrixLinearEquiv.symm.toLinearMap.mkContinuous 1 (by
    intro M
    change ‖matrixLinearEquiv.symm M‖ ≤ 1 * ‖M‖
    rw [one_mul]
    exact elementwise_norm_le_operator M)

/-- An actual continuous-linear equivalence, with continuity justified by the two bounds. -/
def matrixContinuousLinearEquiv : ElementwiseMatrix ≃L[ℝ] OperatorMatrix :=
  { matrixLinearEquiv with
    continuous_toFun := toOperatorCLM.continuous
    continuous_invFun := toElementwiseCLM.continuous }

@[simp] theorem matrixContinuousLinearEquiv_apply (M : ElementwiseMatrix) :
    matrixContinuousLinearEquiv M = matrixLinearEquiv M := rfl

/-- The topology bridge is the homeomorphism induced by the bounded identity and its inverse. -/
def matrixHomeomorph : ElementwiseMatrix ≃ₜ OperatorMatrix :=
  matrixContinuousLinearEquiv.toHomeomorph


@[simp] theorem matrixHomeomorph_entries (M : ElementwiseMatrix) :
    (matrixHomeomorph M).toMatrix = M.toMatrix := rfl

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness at every order is equivalent under the explicit norm bridge. -/
theorem contDiff_operator_iff {n : WithTop ℕ∞} {f : E → ElementwiseMatrix} :
    ContDiff ℝ n (matrixContinuousLinearEquiv ∘ f) ↔ ContDiff ℝ n f :=
  matrixContinuousLinearEquiv.comp_contDiff_iff

/-- Actual Fréchet derivatives transfer by postcomposition with the bounded identity. -/
theorem hasFDerivAt_operator_iff {f : E → ElementwiseMatrix}
    {f' : E →L[ℝ] ElementwiseMatrix} {x : E} :
    HasFDerivAt (matrixContinuousLinearEquiv ∘ f) (toOperatorCLM.comp f') x ↔
      HasFDerivAt f f' x :=
  matrixContinuousLinearEquiv.comp_hasFDerivAt_iff

/-- Even the totalized Fréchet derivative commutes with the norm bridge. -/
theorem fderiv_operator (f : E → ElementwiseMatrix) (x : E) :
    fderiv ℝ (matrixContinuousLinearEquiv ∘ f) x =
      toOperatorCLM.comp (fderiv ℝ f x) :=
  matrixContinuousLinearEquiv.comp_fderiv

/-- The two Fréchet derivatives have literally the same matrix entries. -/
theorem fderiv_operator_entries (f : E → ElementwiseMatrix) (x u : E) :
    (fderiv ℝ (matrixContinuousLinearEquiv ∘ f) x u).toMatrix =
      (fderiv ℝ f x u).toMatrix := by
  rw [fderiv_operator]
  rfl

/-- Transfer an actual real-path derivative to the operator norm. -/
theorem hasDerivAt_operator {f : ℝ → ElementwiseMatrix} {f' : ElementwiseMatrix} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (matrixContinuousLinearEquiv ∘ f) (matrixContinuousLinearEquiv f') t :=
  matrixContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hf

end Calculus

end KnotHolonomy.Dots.Development.MatrixNormBridge
