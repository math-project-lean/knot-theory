import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableWeakDistribution

/-!
# Genuine Schwartz coefficients for the transpose of a native coordinate operator

The principal and zeroth matrices supplied here are actual Schwartz extensions.
A genuine scalar plateau removes the fixed Clifford principal term near the
input support. The full formal transpose then agrees exactly with the supplied
coordinate operator there; its coefficient derivative terms cancel by proved
adjoint and differentiation identities.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology MeasureTheory
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

/-- The actual real Hilbert adjoint is a continuous real-linear coefficient map. -/
def realAdjointCoefficientMap :
    (RealForm →L[ℝ] RealForm) →L[ℝ] (RealForm →L[ℝ] RealForm) :=
  (ContinuousLinearMap.adjoint : (RealForm →L[ℝ] RealForm) ≃ₗᵢ[ℝ]
    (RealForm →L[ℝ] RealForm)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem realAdjointCoefficientMap_apply (T : RealForm →L[ℝ] RealForm) :
    realAdjointCoefficientMap T = T.adjoint := rfl

/-- Actual Schwartz adjoint of the supplied physical real matrix. -/
def realSchwartzAdjoint (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) :
    𝓢(Spatial, RealForm →L[ℝ] RealForm) :=
  SchwartzMap.postcompCLM realAdjointCoefficientMap a

@[simp]
theorem realSchwartzAdjoint_apply
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (x : Spatial) :
    realSchwartzAdjoint a x = (a x).adjoint := rfl

/-- Differentiation commutes with the genuine real adjoint on matrix coefficients. -/
theorem realSchwartzAdjoint_derivative
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (v : Spatial) :
    realSchwartzAdjoint (∂_{v} a) = ∂_{v} (realSchwartzAdjoint a) := by
  apply SchwartzMap.ext
  intro x
  simp only [realSchwartzAdjoint_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : fderiv ℝ (realSchwartzAdjoint a) x =
      realAdjointCoefficientMap.comp (fderiv ℝ a x) :=
    (realAdjointCoefficientMap.hasFDerivAt.comp x (a.hasFDerivAt x)).fderiv
  rw [hd]
  rfl

/-- Actual Schwartz scalar multiple of a fixed physical matrix. -/
def realSchwartzScalarMatrix (chi : 𝓢(Spatial, ℝ))
    (T : RealForm →L[ℝ] RealForm) : 𝓢(Spatial, RealForm →L[ℝ] RealForm) :=
  SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ T) chi

@[simp]
theorem realSchwartzScalarMatrix_apply (chi : 𝓢(Spatial, ℝ))
    (T : RealForm →L[ℝ] RealForm) (x : Spatial) :
    realSchwartzScalarMatrix chi T x = chi x • T := rfl

theorem realSchwartzScalarMatrix_derivative (chi : 𝓢(Spatial, ℝ))
    (T : RealForm →L[ℝ] RealForm) (v : Spatial) :
    realSchwartzScalarMatrix (∂_{v} chi) T = ∂_{v} (realSchwartzScalarMatrix chi T) := by
  apply SchwartzMap.ext
  intro x
  simp only [realSchwartzScalarMatrix_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : fderiv ℝ (realSchwartzScalarMatrix chi T) x =
      (ContinuousLinearMap.toSpanSingleton ℝ T).comp (fderiv ℝ chi x) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ T).hasFDerivAt.comp x
      (chi.hasFDerivAt x)).fderiv
  rw [hd]
  rfl

/-- The actual physical Clifford matrix has its genuine negative as Hilbert adjoint. -/
theorem realClifford_adjoint (v : Spatial) : (clifford v).adjoint = -(clifford v) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left,neg_apply,inner_neg_left]
  have h := clifford_skew v u w
  change ⟪clifford v u,w⟫_ℝ = -⟪u,clifford v w⟫_ℝ at h
  rw [h,neg_neg]

/-- Actual Schwartz perturbation of the fixed Clifford principal matrices. -/
def realTransposePrincipalPerturbation (chi : 𝓢(Spatial, ℝ))
    (A : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (j : Fin 3) : 𝓢(Spatial, RealForm →L[ℝ] RealForm) :=
  -(realSchwartzAdjoint (A j)) - realSchwartzScalarMatrix chi
    (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j))

@[simp]
theorem realTransposePrincipalPerturbation_apply (chi : 𝓢(Spatial, ℝ))
    (A : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (j : Fin 3) (x : Spatial) :
    realTransposePrincipalPerturbation chi A j x =
      -(A j x).adjoint - chi x • clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl

theorem realTransposePrincipalPerturbation_derivative (chi : 𝓢(Spatial, ℝ))
    (A : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (j : Fin 3)
    (v x : Spatial) :
    (∂_{v} (realTransposePrincipalPerturbation chi A j) :
      𝓢(Spatial, RealForm →L[ℝ] RealForm)) x =
      -((∂_{v} (A j) : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) x).adjoint -
        (∂_{v} chi : 𝓢(Spatial, ℝ)) x • clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  simp only [realTransposePrincipalPerturbation,sub_eq_add_neg,
    LineDeriv.lineDerivOp_add,LineDeriv.lineDerivOp_neg,
    ← realSchwartzAdjoint_derivative,← realSchwartzScalarMatrix_derivative,
    add_apply,neg_apply,realSchwartzAdjoint_apply,
    realSchwartzScalarMatrix_apply]

/-- The complete actual zeroth matrix of the formal transpose. -/
def realTransposeZeroth
    (A : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (Z : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) :
    𝓢(Spatial, RealForm →L[ℝ] RealForm) :=
  realSchwartzAdjoint Z - ∑ j : Fin 3, realSchwartzAdjoint
    (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (A j))

@[simp]
theorem realTransposeZeroth_apply
    (A : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (Z : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (x : Spatial) :
    realTransposeZeroth A Z x = (Z x).adjoint - ∑ j : Fin 3,
      ((∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (A j) :
        𝓢(Spatial, RealForm →L[ℝ] RealForm)) x).adjoint := by
  simp only [realTransposeZeroth,sub_apply,sum_apply,
    realSchwartzAdjoint_apply]

/-- Exact global formal-transpose identity, retaining all plateau error terms. -/
theorem realVariableFormalTranspose_transpose_coefficients
    (chi : 𝓢(Spatial, ℝ))
    (A : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (Z : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (phi : 𝓢(Spatial, RealForm))
    (x : Spatial) :
    realVariableFormalTranspose (realTransposePrincipalPerturbation chi A)
      (realTransposeZeroth A Z) phi x =
      (∑ j : Fin 3, (A j x (fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j)) +
        (1 - chi x) • clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
          (fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j)))) +
      Z x (phi x) - ∑ j : Fin 3,
        (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi : 𝓢(Spatial, ℝ)) x •
          clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (phi x) := by
  simp only [realVariableFormalTranspose,realTransposePrincipalPerturbation_apply,
    realTransposePrincipalPerturbation_derivative,realTransposeZeroth_apply,
    map_sub,map_neg,map_sum,map_smul,ContinuousLinearMap.adjoint_adjoint,
    realClifford_adjoint,sub_apply,neg_apply,smul_apply,sum_apply,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    neg_neg,smul_neg,sub_smul,one_smul]
  abel

/-- On an actual plateau germ, the formal transpose is exactly the supplied
coordinate differential expression, without any residual coefficient term. -/
theorem realVariableFormalTranspose_eq_of_plateau
    (chi : 𝓢(Spatial, ℝ))
    (A : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (Z : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (phi : 𝓢(Spatial, RealForm))
    (x : Spatial) (hchi : (chi : Spatial → ℝ) =ᶠ[𝓝 x] fun _ => 1) :
    realVariableFormalTranspose (realTransposePrincipalPerturbation chi A)
      (realTransposeZeroth A Z) phi x =
      (∑ j : Fin 3, A j x (fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
        Z x (phi x) := by
  have hx : chi x = 1 := hchi.eq_of_nhds
  have hd (j : Fin 3) :
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi : 𝓢(Spatial, ℝ)) x = 0 := by
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,hchi.fderiv_eq,
      fderiv_const_apply,zero_apply]
  rw [realVariableFormalTranspose_transpose_coefficients]
  simp only [hx,sub_self,zero_smul,add_zero,hd,Finset.sum_const_zero,sub_zero]

end KnotHolonomy.Dots.Development.FixedConeBridge
