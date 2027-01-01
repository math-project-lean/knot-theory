import GeometryCoframe
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry

/-- Metric contraction is independent of the actual orthonormal basis.
This purely algebraic statement allows different tangent-model topologies. -/
theorem bilinearTrace_orthonormal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r : ℕ} (g : LinearMap.BilinForm ℝ E)
    (b c : Module.Basis (Fin r) ℝ E)
    (hb : ∀ j k, g (b j) (b k) = if j = k then 1 else 0)
    (hc : ∀ j k, g (c j) (c k) = if j = k then 1 else 0)
    (T : LinearMap.BilinForm ℝ E) :
    (∑ j : Fin r, T (b j) (b j)) = ∑ j : Fin r, T (c j) (c j) := by
  have hgb : LinearMap.BilinForm.toMatrix b g = 1 := by
    ext j k
    simpa only [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply] using hb j k
  have hgc : LinearMap.BilinForm.toMatrix c g = 1 := by
    ext j k
    simpa only [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply] using hc j k
  have hp : (b.toMatrix c).transpose * b.toMatrix c = 1 := by
    have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c g
    simpa only [hgb,hgc,Matrix.mul_one] using h
  have hp' : b.toMatrix c * (b.toMatrix c).transpose = 1 :=
    mul_eq_one_comm.mp hp
  have he : Matrix.trace (LinearMap.BilinForm.toMatrix b T) =
      Matrix.trace (LinearMap.BilinForm.toMatrix c T) := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c T,
      Matrix.trace_mul_cycle,hp',Matrix.one_mul]
  simpa only [Matrix.trace, Matrix.diag, LinearMap.BilinForm.toMatrix_apply] using he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
