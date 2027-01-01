import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The only generic Hilbert identity needed for the actual closed pair:
the kernel of the output adjoint is the annihilator of a specified dense
family of input tests. The scalar, inner products, and complete spaces
are fixed here before any large geometric carrier is instantiated.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Function
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.RealHilbertDenseAdjointKernel

universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem realHilbert_adjoint_kernel_iff_dense_annihilator
    (A : X →L[ℝ] Y) (core : I → X) (hcore : DenseRange core) (y : Y) :
    ContinuousLinearMap.adjoint (𝕜 := ℝ) A y = 0 ↔
      ∀ i : I, inner ℝ (A (core i)) y = 0 := by
  constructor
  · intro hy i
    rw [← ContinuousLinearMap.adjoint_inner_right (𝕜 := ℝ) A (core i) y,hy,
      inner_zero_right]
  · intro ht
    have hall (x : X) : inner ℝ (A x) y = 0 := by
      refine hcore.induction_on (p := fun z : X => inner ℝ (A z) y = 0) x ?_ ht
      exact isClosed_eq (by fun_prop) continuous_const
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((ContinuousLinearMap.adjoint_inner_right (𝕜 := ℝ) A
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) A y) y).trans (hall _))

#print axioms realHilbert_adjoint_kernel_iff_dense_annihilator
end KnotHolonomy.ContractRevision20261030.RealHilbertDenseAdjointKernel
end
