import KnotHolonomy.FullContracts20261013.ASDAdjoint

/-!
The literal traceless skew-Hermitian endomorphism model is identified with
the already supplied Hilbert su(2) model by equality of every matrix entry.
Its physical negative-half-trace inner product is preserved by proof.
This does not postulate an unrelated isometry or change the colour frame.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped ComplexConjugate BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.P002I02
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

/-- Fixed standard-basis matrix of the original endomorphism; no norm choice
is used in this algebraic equivalence. -/
def originalEndMatrix : FrobeniusEnd SU2Model ≃ₗ[ℂ] Matrix2 :=
  (FrobeniusEnd.operatorLinearEquiv SU2Model).trans
    (LinearMap.toContinuousLinearMap.symm.trans
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis))

theorem originalEndMatrix_apply (T : FrobeniusEnd SU2Model) (i j : Fin 2) :
    originalEndMatrix T i j =
      FrobeniusEnd.toEnd SU2Model T (EuclideanSpace.basisFun (Fin 2) ℂ j) i := by
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (FrobeniusEnd.toEnd SU2Model T).toLinearMap i j = _
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply]
  rfl

theorem originalEndMatrix_star (T : FrobeniusEnd SU2Model) :
    originalEndMatrix (star T) = (originalEndMatrix T)ᴴ := by
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (FrobeniusEnd.toEnd SU2Model T).adjoint.toLinearMap = _
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  exact LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin 2) ℂ)
    (EuclideanSpace.basisFun (Fin 2) ℂ) _

theorem originalEndMatrix_comp (T U : FrobeniusEnd SU2Model) :
    originalEndMatrix ((FrobeniusEnd.toEnd SU2Model T).comp
      (FrobeniusEnd.toEnd SU2Model U)) = originalEndMatrix T * originalEndMatrix U := by
  exact LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis _ _

theorem originalEndMatrix_trace (T : FrobeniusEnd SU2Model) :
    LinearMap.trace ℂ SU2Model (FrobeniusEnd.toEnd SU2Model T).toLinearMap =
      Matrix.trace (originalEndMatrix T) :=
  LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis _

theorem originalEndMatrix_eq_modelMatrix (T : AdjointModel) :
    originalEndMatrix T.val = modelMatrix T := by
  ext i j
  exact originalEndMatrix_apply T.val i j

theorem originalModelMatrix_mem (T : AdjointModel) : originalEndMatrix T.val ∈ su2 := by
  constructor
  · rw [← originalEndMatrix_star]
    have hs : star T.val = -T.val := (skewAdjoint.mem_iff).mp T.property.1
    rw [hs, map_neg]
  · rw [← originalEndMatrix_trace]
    exact T.property.2

/-- Equality of actual matrices, restricted to the actual su(2) subspaces. -/
def originalModelMatrixEquiv : AdjointModel ≃ₗ[ℝ] su2 where
  toFun T := ⟨originalEndMatrix T.val, originalModelMatrix_mem T⟩
  invFun A := ⟨originalEndMatrix.symm A.val, by
    constructor
    · apply (skewAdjoint.mem_iff).mpr
      apply originalEndMatrix.injective
      rw [originalEndMatrix_star, originalEndMatrix.apply_symm_apply, map_neg,
        originalEndMatrix.apply_symm_apply]
      exact A.property.1
    · change LinearMap.trace ℂ SU2Model
        (FrobeniusEnd.toEnd SU2Model (originalEndMatrix.symm A.val)).toLinearMap = 0
      rw [originalEndMatrix_trace, originalEndMatrix.apply_symm_apply]
      exact A.property.2⟩
  left_inv T := by apply Subtype.ext; exact originalEndMatrix.symm_apply_apply T.val
  right_inv A := by apply Subtype.ext; exact originalEndMatrix.apply_symm_apply A.val
  map_add' T U := by apply Subtype.ext; exact map_add originalEndMatrix T.val U.val
  map_smul' r T := by
    apply Subtype.ext
    exact map_smul (originalEndMatrix.restrictScalars ℝ) r T.val

theorem originalModelMatrixEquiv_readback (T : AdjointModel) :
    (originalModelMatrixEquiv T : Matrix2) = modelMatrix T :=
  originalEndMatrix_eq_modelMatrix T

theorem originalAdjointModel_finrank : Module.finrank ℝ AdjointModel = 3 := by
  calc
    Module.finrank ℝ AdjointModel = Module.finrank ℝ su2 :=
      originalModelMatrixEquiv.finrank_eq
    _ = Module.finrank ℝ (ℝ × ℂ) := coordinateEquiv.symm.finrank_eq
    _ = 3 := by simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- The exact negative-half-trace pairing on the original Frobenius subtype. -/
theorem originalAdjointModel_inner (T U : AdjointModel) :
    inner ℝ T U = -(1 / 2 : ℝ) * (Matrix.trace (modelMatrix T * modelMatrix U)).re := by
  change (inner ℂ T.val U.val).re = _
  rw [FrobeniusEnd.inner_eq_trace]
  have ht : LinearMap.trace ℂ SU2Model
      (((FrobeniusEnd.toEnd SU2Model T.val).adjoint.comp
        (FrobeniusEnd.toEnd SU2Model U.val)).toLinearMap) =
      -(Matrix.trace (modelMatrix T * modelMatrix U)) := by
    rw [originalEndMatrix_trace, originalEndMatrix_comp]
    change Matrix.trace (originalEndMatrix (star T.val) * originalEndMatrix U.val) = _
    rw [originalEndMatrix_star, (originalModelMatrix_mem T).1, Matrix.neg_mul,
      Matrix.trace_neg, originalEndMatrix_eq_modelMatrix, originalEndMatrix_eq_modelMatrix]
  rw [ht]
  simp

/-- The actual matrix-coordinate identification, before proving its metric property. -/
def originalModelHilbertLinearEquiv : AdjointModel ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 :=
  originalModelMatrixEquiv.trans SU2HilbertTrace.toActual.symm.toLinearEquiv

theorem originalModelHilbert_norm (T : AdjointModel) :
    ‖originalModelHilbertLinearEquiv T‖ = ‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change inner ℝ (SU2HilbertTrace.toActual.symm (originalModelMatrixEquiv T))
      (SU2HilbertTrace.toActual.symm (originalModelMatrixEquiv T)) = inner ℝ T T
  rw [SU2HilbertTrace.actual_inner_trace, originalAdjointModel_inner,
    originalModelMatrixEquiv_readback]

/-- The required physical isometry is constructed and its norm law proved. -/
def originalModelHilbertIsometry : AdjointModel ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2 where
  toLinearEquiv := originalModelHilbertLinearEquiv
  norm_map' := originalModelHilbert_norm

theorem originalModelHilbert_matrix (T : AdjointModel) :
    SU2HilbertTrace.toMatrix (originalModelHilbertIsometry T) = modelMatrix T := by
  change SU2HilbertTrace.toMatrix
    (SU2HilbertTrace.toActual.symm (originalModelMatrixEquiv T)) = _
  rw [SU2HilbertTrace.toMatrix_symm, originalModelMatrixEquiv_readback]

/-- This inhabits the original explicit output port, including exact matrix
entries. No new isometry premise is introduced into Raw or GeometryConditions. -/
def originalModelIdentification : ModelIdentification :=
  ⟨originalModelHilbertIsometry, originalModelHilbert_matrix⟩

theorem originalModelIdentificationGoal : ModelIdentificationGoal :=
  ⟨originalModelIdentification⟩

#print axioms originalAdjointModel_finrank
#print axioms originalAdjointModel_inner
#print axioms originalModelIdentificationGoal

end KnotHolonomy.P002I02
