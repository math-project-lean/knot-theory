import KnotHolonomy.FullContracts20261013.ASDAdjoint

/-! Literal, trace-normalized identification of the actual adjoint colour model
with the original three-dimensional boundary Hilbert su(2) model. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointModel
open KnotHolonomy.FullContracts20261013
open ASDAdjoint ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

abbrev standardBasis := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

def matrixLinear : FrobeniusEnd SU2Model ≃ₗ[ℂ] Matrix2 :=
  (FrobeniusEnd.operatorLinearEquiv SU2Model).trans
    (LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix standardBasis standardBasis))

theorem matrixLinear_apply (T : FrobeniusEnd SU2Model) (i j : Fin 2) :
    matrixLinear T i j = FrobeniusEnd.toEnd SU2Model T (EuclideanSpace.basisFun (Fin 2) ℂ j) i := by
  simp [matrixLinear, LinearMap.toMatrix_apply, standardBasis,
    FrobeniusEnd.operatorLinearEquiv, EuclideanSpace.basisFun_repr]
  rfl

theorem matrixLinear_modelMatrix (T : AdjointModel) :
    matrixLinear T.val = modelMatrix T := by
  ext i j
  exact matrixLinear_apply T.val i j

theorem matrixLinear_star (T : FrobeniusEnd SU2Model) :
    matrixLinear (star T) = (matrixLinear T)ᴴ := by
  ext i j
  simp only [matrixLinear_apply, Matrix.conjTranspose_apply]
  have h := ContinuousLinearMap.adjoint_inner_right (FrobeniusEnd.toEnd SU2Model T)
    (EuclideanSpace.basisFun (Fin 2) ℂ i) (EuclideanSpace.basisFun (Fin 2) ℂ j)
  rw [EuclideanSpace.basisFun_inner] at h
  rw [← inner_conj_symm, EuclideanSpace.basisFun_inner] at h
  exact h

theorem matrixLinear_trace (T : FrobeniusEnd SU2Model) :
    FrobeniusEnd.trace SU2Model T = Matrix.trace (matrixLinear T) :=
  LinearMap.trace_eq_matrix_trace ℂ standardBasis (FrobeniusEnd.toEnd SU2Model T).toLinearMap

theorem matrixLinear_su2 (T : AdjointModel) : matrixLinear T.val ∈ su2 := by
  constructor
  · rw [← matrixLinear_star]
    have h : star T.val = -T.val := T.property.1
    rw [h, map_neg]
  · rw [← matrixLinear_trace]
    exact T.property.2

def actualLinear : AdjointModel →ₗ[ℝ] su2 where
  toFun T := ⟨matrixLinear T.val, matrixLinear_su2 T⟩
  map_add' S T := Subtype.ext (matrixLinear.map_add S.val T.val)
  map_smul' r T := Subtype.ext ((matrixLinear.restrictScalars ℝ).map_smul r T.val)

theorem actualLinear_bijective : Function.Bijective actualLinear := by
  constructor
  · intro S T h
    apply Subtype.ext
    apply matrixLinear.injective
    exact congrArg Subtype.val h
  · intro A
    let T := matrixLinear.symm A.val
    have hs : star T = -T := by
      apply matrixLinear.injective
      rw [matrixLinear_star, map_neg]
      change (matrixLinear (matrixLinear.symm A.val))ᴴ = -matrixLinear (matrixLinear.symm A.val)
      rw [matrixLinear.apply_symm_apply]
      exact A.property.1
    have ht : FrobeniusEnd.trace SU2Model T = 0 := by
      rw [matrixLinear_trace]
      change Matrix.trace (matrixLinear (matrixLinear.symm A.val)) = 0
      rw [matrixLinear.apply_symm_apply]
      exact A.property.2
    refine ⟨⟨T,hs,ht⟩, ?_⟩
    apply Subtype.ext
    exact matrixLinear.apply_symm_apply A.val

def actualEquiv : AdjointModel ≃ₗ[ℝ] su2 :=
  LinearEquiv.ofBijective actualLinear actualLinear_bijective

def hilbertEquiv : AdjointModel ≃ₗ[ℝ] HilbertSU2 :=
  actualEquiv.trans toActual.symm.toLinearEquiv

theorem hilbertEquiv_matrix (T : AdjointModel) :
    toMatrix (hilbertEquiv T) = modelMatrix T := by
  change toMatrix (toActual.symm (actualEquiv T)) = _
  rw [toMatrix_symm]
  exact matrixLinear_modelMatrix T

theorem model_norm_sq (T : AdjointModel) :
    ‖T‖ ^ 2 = -(1/2 : ℝ) * (Matrix.trace (modelMatrix T * modelMatrix T)).re := by
  rw [AdjointFiber.norm_sq_trace]
  have hs : (AdjointFiber.toEnd SU2Model T).adjoint = -AdjointFiber.toEnd SU2Model T := T.property.1
  rw [hs, ContinuousLinearMap.neg_comp]
  change (1/2 : ℝ) * (LinearMap.trace ℂ SU2Model
    (-((AdjointFiber.toEnd SU2Model T).comp (AdjointFiber.toEnd SU2Model T)).toLinearMap)).re = _
  rw [map_neg, Complex.neg_re, LinearMap.trace_eq_matrix_trace ℂ standardBasis]
  rw [ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp standardBasis standardBasis standardBasis]
  change (1/2 : ℝ) * -(Matrix.trace (matrixLinear T.val * matrixLinear T.val)).re = _
  rw [matrixLinear_modelMatrix]
  ring

theorem hilbertEquiv_norm (T : AdjointModel) : ‖hilbertEquiv T‖ = ‖T‖ := by
  have h := inner_eq_neg_half_trace (hilbertEquiv T) (hilbertEquiv T)
  rw [real_inner_self_eq_norm_sq, hilbertEquiv_matrix, ← model_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def modelIdentification : ModelIdentification :=
  ⟨{ toLinearEquiv := hilbertEquiv, norm_map' := hilbertEquiv_norm }, hilbertEquiv_matrix⟩

theorem modelIdentification_exists : ModelIdentificationGoal := ⟨modelIdentification⟩

#print axioms modelIdentification
#print axioms modelIdentification_exists

end KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointModel
