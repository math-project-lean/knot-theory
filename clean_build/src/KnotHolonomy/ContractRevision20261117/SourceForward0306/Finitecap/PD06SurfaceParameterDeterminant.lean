import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualOrientationCoefficientWindow
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
local notation "V" => Model 2
local notation "I2" => 𝓡 2
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I2 ∞ Y] [T2Space Y]
theorem orderedPlaneMatrixDet (L : V →L[ℝ] V) :
    (Matrix.det (fun i j : Fin 2 => L (EuclideanSpace.basisFun (Fin 2) ℝ j) i)) = L.det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hh := LinearMap.det_toMatrix b L.toLinearMap
  rw [←show LinearMap.det L.toLinearMap = L.det from rfl,←hh]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply,b,OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
theorem surfaceParam_clock (O : SmoothOrientation (n:=2) Y) (p : Y) (f : V → Y) (z : V)
    (df : MDifferentiableAt I2 I2 f z) (hz : f z ∈ (extChartAt I2 p).source) :
    nativeOrientationParameterCoefficient O f z = GC11.physicalSurfaceChartCoefficient O p (f z) *
      (fderiv ℝ ((extChartAt I2 p) ∘ f) z).det := by
  rw [nativeOrientationParameterCoefficient_fixedChart O p f z df hz,orderedPlaneMatrixDet]
  rfl
#print axioms surfaceParam_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
