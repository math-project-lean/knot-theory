import KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureRegularity
import KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame
import KnotHolonomy.ContractRevision20261024.NativeCPDualConnection
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
The SAME original reduced curvature scalar, pulled back by the SAME
Completion.surfaceCore, is an alternating continuous bilinear form at
each point. Evaluation in the proved genuine source coordinate frame is
smooth. Only the original C.Conditions is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeReducedCurvatureFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open NativeComplexConnectionLocality NativeComplexCurvatureLocalFrame
open NativeComplexCurvatureRegularity NativeProperSourceFrame

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

def nativeReducedSourceTensor (hC : C.Conditions) (p : PuncturedSource d) :
    TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p →L[ℝ] ℂ := by
  letI := S.completion.surfaceT2
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  letI := C.reducedLine.realBundle
  letI := C.reducedLine.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative C.lineReference ∞ := hC.line.1.1
  let D := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  let B := scalarCurvatureTensor (𝓡 2) C.lineReference (Completion.surfaceCore d p)
  let A : TangentSpace (𝓡∂ 2) p →ₗ[ℝ] TangentSpace (𝓡∂ 2) p →ₗ[ℝ] ℂ :=
    { toFun := fun u => (B (D u)).toLinearMap.comp D.toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  exact A.toContinuousBilinearMap

theorem nativeReducedSourceTensor_apply (hC : C.Conditions) (p : PuncturedSource d)
    (v w : TangentSpace (𝓡∂ 2) p) :
    nativeReducedSourceTensor S C hC p v w =
      letI := S.completion.surfaceCharts
      ASDCharacteristicNumbers.reducedCurvatureScalar S.bundle C.reducedLine C.lineReference
        (Completion.surfaceCore d p)
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p v)
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p w) := by
  let := S.completion.surfaceT2
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let := C.reducedLine.fiberBundle
  let := C.reducedLine.complexBundle
  let := C.reducedLine.realBundle
  let := C.reducedLine.smoothBundle
  let : CovariantDerivative.ContMDiffCovariantDerivative C.lineReference ∞ := hC.line.1.1
  change scalarCurvatureTensor (𝓡 2) C.lineReference (Completion.surfaceCore d p)
    (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p v)
    (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p w) = _
  rw [scalarCurvatureTensor_apply]
  rfl

theorem nativeReducedSourceTensor_self (hC : C.Conditions) (p : PuncturedSource d)
    (v : TangentSpace (𝓡∂ 2) p) :
    nativeReducedSourceTensor S C hC p v v = 0 := by
  let := S.completion.surfaceT2
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let := C.reducedLine.fiberBundle
  let := C.reducedLine.complexBundle
  let := C.reducedLine.realBundle
  let := C.reducedLine.smoothBundle
  let : CovariantDerivative.ContMDiffCovariantDerivative C.lineReference ∞ := hC.line.1.1
  change scalarCurvatureTensor (𝓡 2) C.lineReference (Completion.surfaceCore d p)
    (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p v)
    (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p v) = 0
  exact scalarCurvatureTensor_self (𝓡 2) C.lineReference _ _

def nativeReducedFrameScalar (p : PuncturedSource d) : ℂ := by
  letI := S.completion.surfaceCharts
  exact ASDCharacteristicNumbers.reducedCurvatureScalar S.bundle C.reducedLine C.lineReference
    (Completion.surfaceCore d p)
    (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (sourceCoordinateFrame d p 0))
    (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (sourceCoordinateFrame d p 1))

theorem nativeReducedFrameScalar_smooth (hC : C.Conditions) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (nativeReducedFrameScalar S C) := by
  let := S.completion.surfaceT2
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let := C.reducedLine.fiberBundle
  let := C.reducedLine.complexBundle
  let := C.reducedLine.realBundle
  let := C.reducedLine.smoothBundle
  let : CovariantDerivative.ContMDiffCovariantDerivative C.lineReference ∞ := hC.line.1.1
  have hL : GlobalComplexLeibniz (𝓡 2) C.lineReference := hC.line.1.2.1
  let X (i : Fin 2) (p : PuncturedSource d) :=
    mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (sourceCoordinateFrame d p i)
  have hX (i : Fin 2) : ContMDiff (𝓡∂ 2) (𝓡 2).tangent ∞
      (fun p => (⟨Completion.surfaceCore d p, X i p⟩ :
        TangentBundle (𝓡 2) (Completion.Surface d))) := by
    exact (S.completion.surfaceCore_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (sourceCoordinateField_smooth d (EuclideanSpace.basisFun (Fin 2) ℝ i))
  exact scalarCurvature_evaluation_smooth (𝓡 2) C.lineReference (𝓡∂ 2)
    hL S.completion.surfaceCore_smooth (X 0) (X 1) (hX 0) (hX 1)

end KnotHolonomy.ContractRevision20261024.NativeReducedCurvatureFrame
