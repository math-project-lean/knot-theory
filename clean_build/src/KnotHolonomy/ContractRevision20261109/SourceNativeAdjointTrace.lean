import KnotHolonomy.ContractRevision20261109.SourceAdjointTrace
import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound

/-!
Transport the exact adjoint trace factor to the original endomorphism model,
using the existing entry-preserving native model identification. No arbitrary
isometry, new curvature witness, or index assumption is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace KnotHolonomy.ContractRevision20261109.SourceNativeAdjointTrace

open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeWeakCurvatureConstruction NativeAdjointModelIdentification
open NativeSharpCommutatorBound NativeCurvatureTraceBounds
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open SourceAdjointTrace

theorem nativeHilbert_conj_commutator (A : AdjointModel) :
    nativeHilbertEquiv.conj (commutatorContinuous SU2Model A).toLinearMap =
      (adjoint (toActual (nativeHilbertEquiv A))).toLinearMap := by
  apply LinearMap.ext
  intro p
  change nativeHilbertEquiv
    (actualCommutator SU2Model A (nativeHilbertEquiv.symm p)) = _
  rw [nativeHilbert_commutator, nativeHilbertEquiv.apply_symm_apply]
  rfl

theorem native_trace_commutator_product_complex (A B : AdjointModel) :
    (LinearMap.trace ℝ AdjointModel
      ((commutatorContinuous SU2Model A).comp
        (commutatorContinuous SU2Model B)).toLinearMap : ℂ) =
      4 * Matrix.trace (modelMatrix A * modelMatrix B) := by
  rw [← LinearMap.trace_conj' _ nativeHilbertEquiv]
  change (LinearMap.trace ℝ HilbertSU2
    (nativeHilbertEquiv.conj
      ((commutatorContinuous SU2Model A).toLinearMap.comp
        (commutatorContinuous SU2Model B).toLinearMap)) : ℂ) = _
  rw [nativeHilbertEquiv.conj_comp, nativeHilbert_conj_commutator,
    nativeHilbert_conj_commutator]
  have h := actual_trace_adjoint_product
    (toActual (nativeHilbertEquiv A)) (toActual (nativeHilbertEquiv B))
  have hcomp : ((adjoint (toActual (nativeHilbertEquiv A))).comp
      (adjoint (toActual (nativeHilbertEquiv B)))).toLinearMap =
      (adjoint (toActual (nativeHilbertEquiv A))).toLinearMap.comp
        (adjoint (toActual (nativeHilbertEquiv B))).toLinearMap := by rfl
  rw [hcomp] at h
  simpa only [toActual_coe, toMatrix_nativeHilbertEquiv] using h

/-- The literal original rank-two trace pairing is retained. -/
theorem native_trace_commutator_product (A B : AdjointModel) :
    LinearMap.trace ℝ AdjointModel
      ((commutatorContinuous SU2Model A).comp
        (commutatorContinuous SU2Model B)).toLinearMap =
      4 * realTraceProduct SU2Model A B := by
  have h := congrArg Complex.re (native_trace_commutator_product_complex A B)
  simpa [Complex.mul_re, modelMatrix_traceProduct] using h

#print axioms nativeHilbert_conj_commutator
#print axioms native_trace_commutator_product_complex
#print axioms native_trace_commutator_product

end KnotHolonomy.ContractRevision20261109.SourceNativeAdjointTrace
end
