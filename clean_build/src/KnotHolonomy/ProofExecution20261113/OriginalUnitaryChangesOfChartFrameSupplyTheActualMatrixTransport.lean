import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open private conjugateLinearEquiv conjugate_norm from KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
open private matrixOperator_read from KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
set_option maxHeartbeats 40000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport

private theorem matrix_of_the_frame
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : Matrix2)
    (hA : op A = D.toContinuousLinearEquiv.toContinuousLinearMap) :
    star A * A = 1 ∧ A * star A = 1 ∧
    (∀ x, op A x = D x) ∧ (∀ x, op (star A) x = D.symm x) := by
  have hforward (x : SU2Model) : op A x = D x := by
    calc
      op A x = D.toContinuousLinearEquiv.toContinuousLinearMap x :=
        congrArg (fun F : SU2Model →L[ℂ] SU2Model => F x) hA
      _ = D x := rfl
  have hstar : op (star A) = (D.symm : SU2Model →L[ℂ] SU2Model) := by
    calc
      op (star A) = star (op A) := map_star op A
      _ = star (D : SU2Model →L[ℂ] SU2Model) := by
        exact congrArg star hA
      _ = (D.symm : SU2Model →L[ℂ] SU2Model) := D.star_eq_symm
  have hback (x : SU2Model) : op (star A) x = D.symm x := by
    calc
      op (star A) x = (D.symm : SU2Model →L[ℂ] SU2Model) x :=
        congrArg (fun F : SU2Model →L[ℂ] SU2Model => F x) hstar
      _ = D.symm x := rfl
  have hleft : star A * A = 1 := by
    apply op.injective
    rw [map_mul, map_one]
    apply ContinuousLinearMap.ext
    intro x
    change op (star A) (op A x) = x
    calc
      op (star A) (op A x) = D.symm (op A x) := hback _
      _ = D.symm (D x) := congrArg D.symm (hforward x)
      _ = x := D.symm_apply_apply x
  have hright : A * star A = 1 := by
    apply op.injective
    rw [map_mul, map_one]
    apply ContinuousLinearMap.ext
    intro x
    change op A (op (star A) x) = x
    calc
      op A (op (star A) x) = D (op (star A) x) := hforward _
      _ = D (D.symm x) := congrArg D (hback x)
      _ = x := D.apply_symm_apply x
  exact ⟨hleft, hright, hforward, hback⟩

private theorem continuous_matrix_transport
    (A : Matrix2)
    (hleft : star A * A = 1)
    (hright : A * star A = 1) :
    ∃ T : Matrix2 →L[ℝ] Matrix2,
      (∀ M, T M = A * M * star A) ∧
      (∀ M N, T (M * N) = T M * T N) ∧
      (∀ M, (T M).det = M.det) ∧
      T 1 = 1 ∧
      (∀ M, star (T M) = T (star M)) := by
  let C : Matrix2 →ₗ[ℝ] Matrix2 :=
    { toFun := fun M => A * M * star A
      map_add' := by
        intro M N
        change A * (M + N) * star A = A * M * star A + A * N * star A
        rw [mul_add, add_mul]
      map_smul' := by
        intro r M
        change A * (r • M) * star A = r • (A * M * star A)
        rw [mul_smul_comm, smul_mul_assoc] }
  let T : Matrix2 →L[ℝ] Matrix2 := C.toContinuousLinearMap
  have formula (M : Matrix2) : T M = A * M * star A := rfl
  have cancel (N : Matrix2) : star A * T N = N * star A := by
    calc
      star A * T N = star A * (A * N * star A) := by rw [formula]
      _ = star A * (A * (N * star A)) := by rw [mul_assoc A N]
      _ = (star A * A) * (N * star A) := (mul_assoc _ _ _).symm
      _ = N * star A := by rw [hleft, one_mul]
  have product (M N : Matrix2) : T (M * N) = T M * T N := by
    calc
      T (M * N) = A * (M * N) * star A := formula _
      _ = (A * M) * N * star A := by rw [mul_assoc A M N]
      _ = (A * M) * (N * star A) := mul_assoc _ _ _
      _ = (A * M) * (star A * T N) :=
        congrArg (fun X : Matrix2 => (A * M) * X) (cancel N).symm
      _ = (A * M * star A) * T N := (mul_assoc _ _ _).symm
      _ = T M * T N := by rw [formula M]
  -- The determinant of the frame need not be one. Only the product
  -- of its determinant and that of the inverse is used here.
  have det_pair : A.det * (star A).det = 1 := by
    calc
      A.det * (star A).det = (A * star A).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix2).det := congrArg Matrix.det hright
      _ = 1 := Matrix.det_one
  have determinant (M : Matrix2) : (T M).det = M.det := by
    calc
      (T M).det = (A * M * star A).det := congrArg Matrix.det (formula M)
      _ = A.det * M.det * (star A).det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = M.det * (A.det * (star A).det) := by
        rw [mul_comm A.det M.det, mul_assoc]
      _ = M.det := by rw [det_pair, mul_one]
  have identity_value : T 1 = 1 := by
    calc
      T 1 = A * 1 * star A := formula _
      _ = A * star A := by rw [mul_one]
      _ = 1 := hright
  have adjoint_value (M : Matrix2) : star (T M) = T (star M) := by
    calc
      star (T M) = star (A * M * star A) := congrArg star (formula M)
      _ = star (star A) * star (A * M) := star_mul _ _
      _ = A * (star M * star A) := by rw [star_star, star_mul]
      _ = A * star M * star A := (mul_assoc _ _ _).symm
      _ = T (star M) := (formula _).symm
  exact ⟨T, formula, product, determinant, identity_value, adjoint_value⟩

private theorem special_unitary_transport
    (T : Matrix2 →L[ℝ] Matrix2)
    (product : ∀ M N, T (M * N) = T M * T N)
    (determinant : ∀ M, (T M).det = M.det)
    (identity_value : T 1 = 1)
    (adjoint_value : ∀ M, star (T M) = T (star M)) :
    ∃ Φ : SU2 → SU2, ∀ u : SU2, T (u : Matrix2) = (Φ u : Matrix2) := by
  have preserves (u : SU2) :
      T (u : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    let M : Matrix2 := u
    have hunit : star M * M = 1 ∧ M * star M = 1 := u.property.1
    have hdet : M.det = 1 := u.property.2
    have hleft : star (T M) * T M = 1 := by
      calc
        star (T M) * T M = T (star M) * T M := by rw [adjoint_value]
        _ = T (star M * M) := (product _ _).symm
        _ = T 1 := congrArg T hunit.1
        _ = 1 := identity_value
    have hright : T M * star (T M) = 1 := by
      calc
        T M * star (T M) = T M * T (star M) := by rw [adjoint_value]
        _ = T (M * star M) := (product _ _).symm
        _ = T 1 := congrArg T hunit.2
        _ = 1 := identity_value
    have hspecial : (T M).det = 1 := by
      calc
        (T M).det = M.det := determinant M
        _ = 1 := hdet
    have hunitary : T M ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨hleft, hright⟩
    exact ⟨hunitary, hspecial⟩
  let Φ : SU2 → SU2 := fun u => ⟨T (u : Matrix2), preserves u⟩
  have value (u : SU2) : T (u : Matrix2) = (Φ u : Matrix2) := by
    change T (u : Matrix2) =
      ((⟨T (u : Matrix2), preserves u⟩ : SU2) : Matrix2)
    rfl
  exact ⟨Φ, value⟩

private theorem transport_on_vectors
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : Matrix2)
    (hforward : ∀ x, op A x = D x)
    (hback : ∀ x, op (star A) x = D.symm x)
    (T : Matrix2 →L[ℝ] Matrix2)
    (formula : ∀ M, T M = A * M * star A) :
    ∀ M x, op (T M) (D x) = D (op M x) := by
  intro M x
  have inverse_value : op (star A) (D x) = x := by
    calc
      op (star A) (D x) = D.symm (D x) := hback _
      _ = x := D.symm_apply_apply x
  have product_value :
      op (T M) = (op A * op M) * op (star A) := by
    calc
      op (T M) = op (A * M * star A) := congrArg op (formula M)
      _ = op (A * M) * op (star A) := map_mul op _ _
      _ = (op A * op M) * op (star A) := by rw [map_mul]
  calc
    op (T M) (D x) = ((op A * op M) * op (star A)) (D x) :=
      congrArg (fun F : SU2Model →L[ℂ] SU2Model => F (D x)) product_value
    _ = op A (op M (op (star A) (D x))) := rfl
    _ = op A (op M x) := by rw [inverse_value]
    _ = D (op M x) := hforward _

private theorem adjoint_transport_and_reading
    (D : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (T : Matrix2 →L[ℝ] Matrix2)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (read_value : ∀ v, op (matrixRead v) = ASDAdjoint.AdjointFiber.toEnd SU2Model v)
    (intertwine : ∀ M x, op (T M) (D x) = D (op M x)) :
    ∃ σ : V ≃ₗᵢ[ℝ] V,
      (∀ v x, ASDAdjoint.AdjointFiber.toEnd SU2Model (σ v) (D x) =
        D (ASDAdjoint.AdjointFiber.toEnd SU2Model v x)) ∧
      (∀ v, T (matrixRead v) = matrixRead (σ v)) := by
  let σ : V ≃ₗᵢ[ℝ] V :=
    { toLinearEquiv := conjugateLinearEquiv D
      norm_map' := conjugate_norm D }
  have on_vectors (v : V) (x : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (σ v) (D x) =
        D (ASDAdjoint.AdjointFiber.toEnd SU2Model v x) := by
    change D (ASDAdjoint.AdjointFiber.toEnd SU2Model v (D.symm (D x))) =
      D (ASDAdjoint.AdjointFiber.toEnd SU2Model v x)
    rw [D.symm_apply_apply]
  have on_image (v : V) (x : SU2Model) :
      op (T (matrixRead v)) (D x) = op (matrixRead (σ v)) (D x) := by
    calc
      op (T (matrixRead v)) (D x) = D (op (matrixRead v) x) := intertwine _ _
      _ = D (ASDAdjoint.AdjointFiber.toEnd SU2Model v x) := by
        rw [read_value v]
      _ = ASDAdjoint.AdjointFiber.toEnd SU2Model (σ v) (D x) :=
        (on_vectors v x).symm
      _ = op (matrixRead (σ v)) (D x) := by rw [read_value (σ v)]
  have on_matrices (v : V) : T (matrixRead v) = matrixRead (σ v) := by
    apply op.injective
    apply ContinuousLinearMap.ext
    intro y
    let x := D.symm y
    have hx : D x = y := D.apply_symm_apply y
    calc
      op (T (matrixRead v)) y = op (T (matrixRead v)) (D x) :=
        congrArg (op (T (matrixRead v))) hx.symm
      _ = op (matrixRead (σ v)) (D x) := on_image v x
      _ = op (matrixRead (σ v)) y :=
        congrArg (op (matrixRead (σ v))) hx
  exact ⟨σ, on_vectors, on_matrices⟩

theorem each_unitary_identification_transports_the_actual_adjoint_matrix_and_all_special_unitary_values :
  ∀ (D : SU2Model ≃ₗᵢ[ℂ] SU2Model),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let A := op.symm D.toContinuousLinearEquiv.toContinuousLinearMap
    star A * A = 1 ∧ A * star A = 1 ∧
    (∀ x, op A x = D x) ∧ (∀ x, op (star A) x = D.symm x) ∧
    ∃ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
      (∀ v x, ASDAdjoint.AdjointFiber.toEnd SU2Model (σ v) (D x) =
        D (ASDAdjoint.AdjointFiber.toEnd SU2Model v x)) ∧
      (∀ M, T₂ M = A * M * star A) ∧
      (∀ M x, op (T₂ M) (D x) = D (op M x)) ∧
      (∀ M, (T₂ M).det = M.det) ∧
      (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) ∧
      (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) ∧
      (∀ M N, T₂ (M * N) = T₂ M * T₂ N) := by
  intro D
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let A := op.symm D.toContinuousLinearEquiv.toContinuousLinearMap
  have hA : op A = D.toContinuousLinearEquiv.toContinuousLinearMap :=
    op.apply_symm_apply _
  obtain ⟨hleft, hright, hforward, hback⟩ := matrix_of_the_frame D op A hA
  obtain ⟨T₂, formula, product, determinant, identity_value, adjoint_value⟩ :=
    continuous_matrix_transport A hleft hright
  have intertwine : ∀ M x, op (T₂ M) (D x) = D (op M x) :=
    transport_on_vectors D op A hforward hback T₂ formula
  have read_value (v : V) :
      op (matrixRead v) = ASDAdjoint.AdjointFiber.toEnd SU2Model v :=
    matrixOperator_read v
  obtain ⟨σ, on_vectors, on_matrices⟩ :=
    adjoint_transport_and_reading D T₂ op read_value intertwine
  obtain ⟨Φ, on_group⟩ :=
    special_unitary_transport T₂ product determinant identity_value adjoint_value
  exact ⟨hleft, hright, hforward, hback, σ, T₂, Φ,
    on_vectors, formula, intertwine, determinant, on_matrices, on_group, product⟩

end KnotHolonomy.ProofExecution20261113.OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
