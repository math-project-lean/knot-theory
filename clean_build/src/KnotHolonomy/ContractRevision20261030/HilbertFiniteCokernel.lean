import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Only the finite-cokernel direction for the SAME bounded Hilbert map.
The physical ordinary-L2 adjoint must be identified at the actual caller;
this file does not identify the Sobolev Hilbert adjoint with that physical
operator and does not claim an actual Fredholm theorem.
SOURCE_ONLY until a matching native kernel-on receipt is available. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.HilbertFiniteCokernel

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem finiteDimensional_cokernel_of_adjoint_kernel
    (L : X →L[ℝ] Y) (hclosed : IsClosed (range L))
    (hker : FiniteDimensional ℝ (ContinuousLinearMap.adjoint L).ker) :
    FiniteDimensional ℝ (Y ⧸ L.range) := by
  letI : CompleteSpace L.range := hclosed.completeSpace_coe
  letI : FiniteDimensional ℝ L.rangeᗮ := by
    rw [L.orthogonal_range]
    exact hker
  exact FiniteDimensional.of_injective L.range.quotientEquivOrthogonal.toLinearEquiv.toLinearMap
    L.range.quotientEquivOrthogonal.injective

#print axioms finiteDimensional_cokernel_of_adjoint_kernel
end KnotHolonomy.ContractRevision20261030.HilbertFiniteCokernel
end
