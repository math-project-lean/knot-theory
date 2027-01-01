import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-! The Gram determinant change of variables, in arbitrary finite dimension.
The absolute determinant is derived, retaining orientation independently. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Module
open scoped Matrix

namespace P038.BoundaryDensity

theorem gram_pullback_density
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Basis ι ℝ V) (g : LinearMap.BilinForm ℝ V) (L : V →ₗ[ℝ] V) :
    Real.sqrt (Matrix.det (fun i j => g (L (b i)) (L (b j)))) =
      |L.det| * Real.sqrt (Matrix.det (fun i j => g (b i) (b j))) := by
  have hmat : (fun i j => g (L (b i)) (L (b j))) =
      (LinearMap.toMatrix b b L)ᵀ * (LinearMap.BilinForm.toMatrix b g) *
        LinearMap.toMatrix b b L := by
    calc
      _ = LinearMap.BilinForm.toMatrix b (g.comp L L) := by
        ext i j
        simp
      _ = _ := LinearMap.BilinForm.toMatrix_comp b b g L L
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix]
  have hdet : L.det * (LinearMap.BilinForm.toMatrix b g).det * L.det =
      L.det ^ 2 * (LinearMap.BilinForm.toMatrix b g).det := by ring
  have hbase : LinearMap.BilinForm.toMatrix b g = (fun i j => g (b i) (b j)) := by
    ext i j
    simp
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, hbase]

theorem continuous_gram_pullback_density
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Basis ι ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ) (L : V →L[ℝ] V) :
    Real.sqrt (Matrix.det (fun i j => g (L (b i)) (L (b j)))) =
      |L.det| * Real.sqrt (Matrix.det (fun i j => g (b i) (b j))) :=
  gram_pullback_density b g.toBilinForm L.toLinearMap

#print axioms gram_pullback_density

end P038.BoundaryDensity
