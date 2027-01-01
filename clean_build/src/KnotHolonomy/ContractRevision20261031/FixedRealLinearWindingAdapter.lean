import KnotHolonomy.Topology.ComplexLinearLocalWinding
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The single matrix bridge needed to apply the existing verified real
local winding theorem to an actual injective normal differential. No
homotopy, error estimate or circle fundamental-group theory is rebuilt.
SOURCE_ONLY until native and recursive-axiom verification. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261031.FixedRealLinearWindingAdapter
open KnotHolonomy.Topology.ComplexLinearLocalWinding

theorem realMatrix_det_ne_zero_of_injective (J : ℂ →L[ℝ] ℂ)
    (hJ : Function.Injective J) : (realMatrix J).det ≠ 0 := by
  have hmat : realMatrix J=
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI J.toLinearMap := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realMatrix,LinearMap.toMatrix_apply,Complex.coe_basisOneI,
        Complex.coe_basisOneI_repr]
  rw [hmat,LinearMap.det_toMatrix]
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
    (LinearMap.ker_eq_bot.mpr hJ)

#print axioms realMatrix_det_ne_zero_of_injective
end KnotHolonomy.ContractRevision20261031.FixedRealLinearWindingAdapter
end
