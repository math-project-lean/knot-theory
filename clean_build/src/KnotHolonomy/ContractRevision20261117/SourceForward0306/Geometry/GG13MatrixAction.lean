import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameConnection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Fully specified original rank-two complex matrix representation. -/
def complexMatrixAction : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)

/-- The original rank-two matrix, acting on the original Euclidean SU2Model.
Restricting the scalar field does not change a matrix, vector, or connection. -/
def matrixActionRealLinear : Matrix2 →ₗ[ℝ] (SU2Model →L[ℝ] SU2Model) where
  toFun A := (complexMatrixAction A).restrictScalars ℝ
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro v
    change (complexMatrixAction (A+B)) v =
      (complexMatrixAction A) v+(complexMatrixAction B) v
    rw [map_add]
    rfl
  map_smul' r A := by
    apply ContinuousLinearMap.ext
    intro v
    change (complexMatrixAction (r • A)) v = r • ((complexMatrixAction A) v)
    rw [← IsScalarTower.algebraMap_smul ℂ r A,map_smul]
    exact IsScalarTower.algebraMap_smul ℂ r _

/-- A bounded real-linear adapter, with the finite-dimensional topology of the
same physical matrices. No matrix operator norm is called Frobenius norm. -/
def matrixActionReal : Matrix2 →L[ℝ] (SU2Model →L[ℝ] SU2Model) :=
  matrixActionRealLinear.toContinuousLinearMap

theorem matrixActionReal_apply (A : Matrix2) (v : SU2Model) :
    matrixActionReal A v = WithLp.toLp 2
      (fun i => ∑ j : Fin 2, A i j * v.ofLp j) := by
  change (complexMatrixAction A) (WithLp.toLp 2 v.ofLp) =
    WithLp.toLp 2 (A.mulVec v.ofLp)
  exact Matrix.toEuclideanCLM_toLp A v.ofLp

theorem matrixActionReal_mul (A B : Matrix2) :
    matrixActionReal (A*B) = (matrixActionReal A).comp (matrixActionReal B) := by
  apply ContinuousLinearMap.ext
  intro v
  change (complexMatrixAction (A*B)) v =
    (complexMatrixAction A) ((complexMatrixAction B) v)
  rw [map_mul]
  rfl

theorem matrixActionReal_one : matrixActionReal 1 = ContinuousLinearMap.id ℝ SU2Model := by
  apply ContinuousLinearMap.ext
  intro v
  change (complexMatrixAction 1) v = v
  rw [map_one]
  rfl

theorem matrixActionReal_injective : Function.Injective matrixActionReal := by
  intro A B h
  apply complexMatrixAction.injective
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : SU2Model →L[ℝ] SU2Model => L v) h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction.matrixActionReal_apply
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction.matrixActionReal_mul
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction.matrixActionReal_injective
