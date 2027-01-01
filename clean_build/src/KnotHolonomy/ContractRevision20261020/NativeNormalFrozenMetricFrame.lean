import KnotHolonomy.ContractRevision20261020.NativeFrozenMetricFrame
import KnotHolonomy.ContractRevision20261020.NativeNormalFrozenHodgeMatrix

/-! Actual full normal-cover specialization; all geometry is derived from the unchanged original setup. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
  ENNReal SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeFourierRegularity NativeMetricCoordinates
open NativeNormalCoverMetricGram NativeNormalCoverHodge NativeNormalCoverSignedDensity
open NativeNormalFullCoverOrientation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (setup : ASDSetup.Raw.{u} d nu omega) (hsetup : setup.GeometryConditions)

/-- This genuine continuous linear equivalence is the transpose of
the actual frozen inverse-square-root coordinate frame. -/
def nativeNormalFrozenMetricFourierFrame (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) : Model 4 ≃L[ℝ] Model 4 :=
  (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (nativeNormalFrozenFrameMatrix setup s z₀)ᵀ (by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (nativeNormalMetricSqrt_posDef setup s z₀ hz₀).inv.isUnit)).toContinuousLinearEquiv

theorem nativeNormalFrozenMetricFourierFrame_toLinearMap (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) :
    (nativeNormalFrozenMetricFourierFrame setup s z₀ hz₀).toContinuousLinearMap.toLinearMap =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (nativeNormalFrozenFrameMatrix setup s z₀)ᵀ := rfl

theorem nativeNormalFrozenMetricFourierFrame_directions (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) (i : Fin 4) :
    nativeFrozenFrameDirections (nativeNormalFrozenMetricFourierFrame setup s z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ) i =
        nativeConstantMatrixFrame (nativeNormalFrozenFrameMatrix setup s z₀) i := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let P := nativeNormalFrozenFrameMatrix setup s z₀
  have ha : ((nativeNormalFrozenMetricFourierFrame setup s z₀ hz₀).toContinuousLinearMap.toLinearMap).adjoint =
      Matrix.toLin b.toBasis b.toBasis P := by
    rw [nativeNormalFrozenMetricFourierFrame_toLinearMap,
      ← Matrix.toLin_conjTranspose b b,
      Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose]
  change (nativeNormalFrozenMetricFourierFrame setup s z₀ hz₀).toContinuousLinearMap.adjoint.toLinearMap (b i) = _
  rw [← ContinuousLinearMap.adjoint_toLinearMap,ha]
  change (Matrix.toLin b.toBasis b.toBasis P) (b.toBasis i) = _
  rw [Matrix.toLin_self]
  rfl

theorem nativeNormalFrozenMetricLaplacian_eq_original_inverseMetric
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) (f : 𝓢'(Model 4,W)) :
    nativeFrozenLaplacian (nativeNormalFrozenMetricFourierFrame setup s z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ) f =
      ∑ r : Fin 4, ∑ t : Fin 4, (nativeNormalCoverGram setup s z₀)⁻¹ r t •
        ∂_{EuclideanSpace.basisFun (Fin 4) ℝ r}
          (∂_{EuclideanSpace.basisFun (Fin 4) ℝ t} f) := by
  change nativeFrameLaplacian
    (nativeFrozenFrameDirections (nativeNormalFrozenMetricFourierFrame setup s z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ)) f = _
  have hv : nativeFrozenFrameDirections (nativeNormalFrozenMetricFourierFrame setup s z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ) =
        nativeConstantMatrixFrame (nativeNormalFrozenFrameMatrix setup s z₀) :=
    funext (nativeNormalFrozenMetricFourierFrame_directions setup s z₀ hz₀)
  rw [hv,nativeConstantMatrixFrame_laplacian,← nativeNormalMetric_inverse_frozenFrame setup s z₀ hz₀]

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
