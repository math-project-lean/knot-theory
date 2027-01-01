import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointForward
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21MatrixForwardODE
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21AdjointForward GG21ScalarBoundary

theorem givenAdjointCurve_matrix_deriv (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    HasDerivAt (fun s=>modelMatrix (givenAdjointCurve α t0 A s))
      (-((α t • BoundaryModel.generator)*modelMatrix (givenAdjointCurve α t0 A t) -
        modelMatrix (givenAdjointCurve α t0 A t)*(α t • BoundaryModel.generator))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert givenAdjointCurve_diagonal_deriv α t0 A 0 t using 1 <;>
      simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,BoundaryModel.generator,Complex.real_smul] <;> ring
  · convert givenAdjointCurve_upper_deriv α hα t0 A t using 1 <;>
      simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,BoundaryModel.generator,Complex.real_smul] <;> ring
  · convert givenAdjointCurve_lower_deriv α hα t0 A t using 1 <;>
      simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,BoundaryModel.generator,Complex.real_smul] <;> ring
  · convert givenAdjointCurve_diagonal_deriv α t0 A 1 t using 1 <;>
      simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,BoundaryModel.generator,Complex.real_smul] <;> ring
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21MatrixForwardODE
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21MatrixForwardODE.givenAdjointCurve_matrix_deriv
