import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeMatrix
import KnotHolonomy.ContractRevision20261020.NativeFrozenEllipticResolvent
import KnotHolonomy.ContractRevision20261020.NativeFrameHodgeDefect

/-! The frozen Fourier frame is constructed from the SAME original
fixed-chart metric. Its actual adjoint directions are the columns of
the actual inverse-square-root Gram matrix, and its actual Laplacian
is precisely the original frozen inverse-metric principal part. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
  SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus NativeMetricCoordinates LineDeriv

def nativeConstantMatrixFrame (P : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : Model 4 :=
  ∑ j : Fin 4, P j i • EuclideanSpace.basisFun (Fin 4) ℝ j

section Distribution
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem nativeConstantMatrixFrame_lineDeriv
    (P : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) (f : 𝓢'(Model 4,W)) :
    ∂_{nativeConstantMatrixFrame P i} f =
      ∑ j : Fin 4, P j i • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f := by
  simp only [nativeConstantMatrixFrame,lineDerivOp_left_sum,lineDerivOp_left_smul]

theorem nativeConstantMatrixFrame_laplacian
    (P : Matrix (Fin 4) (Fin 4) ℝ) (f : 𝓢'(Model 4,W)) :
    nativeFrameLaplacian (nativeConstantMatrixFrame P) f =
      ∑ r : Fin 4, ∑ s : Fin 4, (P*Pᵀ) r s •
        ∂_{EuclideanSpace.basisFun (Fin 4) ℝ r}
          (∂_{EuclideanSpace.basisFun (Fin 4) ℝ s} f) := by
  simp only [nativeFrameLaplacian,nativeConstantMatrixFrame_lineDeriv,
    lineDerivOp_sum,lineDerivOp_smul,Finset.smul_sum,smul_smul,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_smul]
  calc
    (∑ i : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, (P r i*P s i) •
      ∂_{EuclideanSpace.basisFun (Fin 4) ℝ s}
        (∂_{EuclideanSpace.basisFun (Fin 4) ℝ r} f)) =
      ∑ i : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, (P r i*P s i) •
        ∂_{EuclideanSpace.basisFun (Fin 4) ℝ r}
          (∂_{EuclideanSpace.basisFun (Fin 4) ℝ s} f) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      rw [nativeDistribution_lineDeriv_comm f]
    _ =
      ∑ r : Fin 4, ∑ i : Fin 4, ∑ s : Fin 4, (P r i*P s i) •
      ∂_{EuclideanSpace.basisFun (Fin 4) ℝ r}
        (∂_{EuclideanSpace.basisFun (Fin 4) ℝ s} f) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      exact Finset.sum_comm

end Distribution

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

/-- This genuine continuous linear equivalence is the transpose of
the actual frozen inverse-square-root coordinate frame. -/
def nativeFrozenMetricFourierFrame (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) : Model 4 ≃L[ℝ] Model 4 :=
  (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (nativeFrozenChartFrameMatrix G g a z₀)ᵀ (by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (nativeChartMetricSqrt_posDef G g a z₀ hz₀).inv.isUnit)).toContinuousLinearEquiv

theorem nativeFrozenMetricFourierFrame_toLinearMap (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) :
    (nativeFrozenMetricFourierFrame G g a z₀ hz₀).toContinuousLinearMap.toLinearMap =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (nativeFrozenChartFrameMatrix G g a z₀)ᵀ := rfl

theorem nativeFrozenMetricFourierFrame_directions (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) (i : Fin 4) :
    nativeFrozenFrameDirections (nativeFrozenMetricFourierFrame G g a z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ) i =
        nativeConstantMatrixFrame (nativeFrozenChartFrameMatrix G g a z₀) i := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let P := nativeFrozenChartFrameMatrix G g a z₀
  have ha : ((nativeFrozenMetricFourierFrame G g a z₀ hz₀).toContinuousLinearMap.toLinearMap).adjoint =
      Matrix.toLin b.toBasis b.toBasis P := by
    rw [nativeFrozenMetricFourierFrame_toLinearMap,
      ← Matrix.toLin_conjTranspose b b,
      Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose]
  change (nativeFrozenMetricFourierFrame G g a z₀ hz₀).toContinuousLinearMap.adjoint.toLinearMap (b i) = _
  rw [← ContinuousLinearMap.adjoint_toLinearMap,ha]
  change (Matrix.toLin b.toBasis b.toBasis P) (b.toBasis i) = _
  rw [Matrix.toLin_self]
  rfl

theorem nativeFrozenMetricLaplacian_eq_original_inverseMetric
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) (f : 𝓢'(Model 4,W)) :
    nativeFrozenLaplacian (nativeFrozenMetricFourierFrame G g a z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ) f =
      ∑ r : Fin 4, ∑ s : Fin 4, (chartMetric g a z₀)⁻¹ r s •
        ∂_{EuclideanSpace.basisFun (Fin 4) ℝ r}
          (∂_{EuclideanSpace.basisFun (Fin 4) ℝ s} f) := by
  change nativeFrameLaplacian
    (nativeFrozenFrameDirections (nativeFrozenMetricFourierFrame G g a z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ)) f = _
  have hv : nativeFrozenFrameDirections (nativeFrozenMetricFourierFrame G g a z₀ hz₀)
      (EuclideanSpace.basisFun (Fin 4) ℝ) =
        nativeConstantMatrixFrame (nativeFrozenChartFrameMatrix G g a z₀) :=
    funext (nativeFrozenMetricFourierFrame_directions G g a z₀ hz₀)
  rw [hv,nativeConstantMatrixFrame_laplacian,← nativeChartMetric_inverse_frozenFrame G g a z₀ hz₀]

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
