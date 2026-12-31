import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
run_cmd do let err ← IO.getStderr; err.putStrLn "B37_BOUNDARY:BEGIN:NOT_PASS"; err.flush

private abbrev b := EuclideanSpace.basisFun (Fin 2) ℂ

private theorem clm_ext {A B : SU2Model →L[ℂ] SU2Model}
    (h : A.toLinearMap = B.toLinearMap) : A = B := by
  ext x i
  exact congrArg (fun f : SU2Model →ₗ[ℂ] SU2Model => f x i) h

private theorem matrix_eq (T : ASDAdjoint.AdjointModel) :
    ASDAdjoint.modelMatrix T = LinearMap.toMatrix b.toBasis b.toBasis
      (ASDAdjoint.AdjointFiber.toEnd SU2Model T).toLinearMap := by
  ext i j
  simp [ASDAdjoint.modelMatrix, LinearMap.toMatrix_apply, b]

private theorem skew_end (T : ASDAdjoint.AdjointModel) :
    (ASDAdjoint.AdjointFiber.toEnd SU2Model T).adjoint =
      -(ASDAdjoint.AdjointFiber.toEnd SU2Model T) := by
  have h := T.property.1
  change star T.val = -T.val at h
  exact h

private theorem trace_end (T : ASDAdjoint.AdjointModel) :
    LinearMap.trace ℂ SU2Model (ASDAdjoint.AdjointFiber.toEnd SU2Model T).toLinearMap = 0 := by
  have h := T.property.2
  change ASDAdjoint.FrobeniusEnd.trace SU2Model T.val = 0 at h
  exact h

theorem modelMatrix_mem_su2 : ∀ (T : ASDAdjoint.AdjointModel),
    ASDAdjoint.modelMatrix T ∈ KnotHolonomy.Analysis.SU2AngularConnection.su2 := by
  intro T
  rw [mem_su2, matrix_eq]
  constructor
  · rw [← LinearMap.toMatrix_adjoint b b, ContinuousLinearMap.adjoint_toLinearMap,
      skew_end]
    simp
  · rw [← LinearMap.trace_eq_matrix_trace ℂ b.toBasis, trace_end]

private def matrixToModel (M : su2) : ASDAdjoint.AdjointModel := by
  let A : ASDAdjoint.FrobeniusEnd SU2Model :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
      ((M : Matrix2).toEuclideanLin.toContinuousLinearMap)
  have hM := (mem_su2 (M : Matrix2)).mp M.property
  refine ⟨A, ?_⟩
  constructor
  · change star A = -A
    change ((M : Matrix2).toEuclideanLin.toContinuousLinearMap).adjoint =
      -((M : Matrix2).toEuclideanLin.toContinuousLinearMap)
    apply clm_ext
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    change (M : Matrix2).toEuclideanLin.adjoint = -(M : Matrix2).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.1]
    simp
  · change LinearMap.trace ℂ SU2Model
      ((M : Matrix2).toEuclideanLin.toContinuousLinearMap.toLinearMap) = 0
    change LinearMap.trace ℂ SU2Model (M : Matrix2).toEuclideanLin = 0
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simpa using hM.2

private theorem matrix_matrixToModel (M : su2) :
    ASDAdjoint.modelMatrix (matrixToModel M) = (M : Matrix2) := by
  rw [matrix_eq]
  change LinearMap.toMatrix b.toBasis b.toBasis (M : Matrix2).toEuclideanLin = M
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.toMatrix_toLin b.toBasis b.toBasis M

private theorem model_matrix_injective : Function.Injective ASDAdjoint.modelMatrix := by
  intro T U h
  apply Subtype.ext
  apply clm_ext
  apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
  calc
    _ = ASDAdjoint.modelMatrix T := (matrix_eq T).symm
    _ = ASDAdjoint.modelMatrix U := h
    _ = _ := matrix_eq U

private def modelActualEquiv : ASDAdjoint.AdjointModel ≃ₗ[ℝ] su2 where
  toFun T := ⟨ASDAdjoint.modelMatrix T, modelMatrix_mem_su2 T⟩
  invFun := matrixToModel
  left_inv T := model_matrix_injective (matrix_matrixToModel _)
  right_inv M := Subtype.ext (matrix_matrixToModel M)
  map_add' T U := by
    apply Subtype.ext
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]
  map_smul' r T := by
    apply Subtype.ext
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]

def modelLinearEquiv : ASDAdjoint.AdjointModel ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 :=
  modelActualEquiv.trans SU2HilbertTrace.toActual.symm.toLinearEquiv

theorem modelLinearEquiv_full_value : ∀ (T : ASDAdjoint.AdjointModel),
    SU2HilbertTrace.toMatrix (modelLinearEquiv T) = ASDAdjoint.modelMatrix T := by
  intro T
  exact SU2HilbertTrace.toMatrix_symm (modelActualEquiv T)

run_cmd do let err ← IO.getStderr; err.putStrLn "B37_BOUNDARY:MATRIX_BIJECTION:NOT_PASS"; err.flush

theorem modelLinearEquiv_norm : ∀ (T : ASDAdjoint.AdjointModel),
    ‖modelLinearEquiv T‖ = ‖T‖ := by
  intro T
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := ASDAdjoint.AdjointFiber.norm_sq_trace SU2Model T
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis] at h
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint b b,
    ← matrix_eq] at h
  have hs := (mem_su2 (ASDAdjoint.modelMatrix T)).mp (modelMatrix_mem_su2 T)
  rw [hs.1] at h
  simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  have hp := SU2HilbertTrace.neg_trace_square_re (modelLinearEquiv T)
  rw [modelLinearEquiv_full_value] at hp
  linarith

run_cmd do let err ← IO.getStderr; err.putStrLn "B37_BOUNDARY:NORM:NOT_PASS"; err.flush

def modelIdentification : ASDAdjoint.ModelIdentification :=
  ⟨{ toLinearEquiv := modelLinearEquiv
     norm_map' := modelLinearEquiv_norm }, modelLinearEquiv_full_value⟩

theorem modelIdentification_full_value : ∀ (T : ASDAdjoint.AdjointModel),
    SU2HilbertTrace.toMatrix (modelIdentification.val T) = ASDAdjoint.modelMatrix T :=
  modelIdentification.property

theorem modelIdentificationGoal : ASDAdjoint.ModelIdentificationGoal :=
  ⟨modelIdentification⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B37_BOUNDARY:PACK:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B37_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointModelIdentification


