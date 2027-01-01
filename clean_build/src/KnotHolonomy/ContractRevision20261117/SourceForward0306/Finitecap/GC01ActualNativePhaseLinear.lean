import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeFrameTransition
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNativeCoverTransition SourceCapFullDiskSmoothTransition

def actualNativeRotationLinear (c : ℂ) : E2 →L[ℝ] E2 :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (c • normalComplexCLM)

theorem actualNativeRotationLinear_readback (c : ℂ) (v : E2) :
    actualNativeRotationLinear c v = nativeNormalRotation c v := rfl

theorem actualNativeRotation_hasFDerivAt (c : ℂ) (v : E2) :
    HasFDerivAt (nativeNormalRotation c) (actualNativeRotationLinear c) v :=
  (actualNativeRotationLinear c).hasFDerivAt

def actualNativeRotationCoordinates (c : ℂ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.comp
    ((actualNativeRotationLinear c).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap)

theorem actualNativeRotationCoordinates_matrix (c : ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (actualNativeRotationCoordinates c) = !![c.re,-c.im;c.im,c.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply,actualNativeRotationCoordinates,
      actualNativeRotationLinear,normalComplexCLM,Complex.mul_re,Complex.mul_im]

#print axioms actualNativeRotation_hasFDerivAt
#print axioms actualNativeRotationCoordinates_matrix
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
