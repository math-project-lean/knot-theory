import Gauge1097Determinant
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02.Reentry983 GG08Reentry1031

theorem gram1097_pullback_det (M:(Model 4)→L[ℝ](Model 4)→L[ℝ]ℝ) (r:(Model 4)≃L[ℝ](Model 4)):
 (Matrix.det (fun i j:Fin 4=>M (r (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (r (EuclideanSpace.basisFun (Fin 4) ℝ j))))=
 r.toLinearMap.det^2 * Matrix.det (fun i j:Fin 4=>M
  (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=by
 let b:=(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
 have eq:=LinearMap.BilinForm.toMatrix_comp b b M.toBilinForm r.toLinearMap r.toLinearMap
 have h:=congrArg Matrix.det eq
 rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix] at h
 have left:(LinearMap.BilinForm.toMatrix b) (M.toBilinForm.comp r.toLinearMap r.toLinearMap)=
   (fun i j:Fin 4=>M (r (b i)) (r (b j))):=by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl
 have right:(LinearMap.BilinForm.toMatrix b) M.toBilinForm=
   (fun i j:Fin 4=>M (b i) (b j)):=by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl
 rw [left,right] at h
 change Matrix.det (fun i j:Fin 4=>M (r (b i)) (r (b j))) = _
 rw [h]
 have bi (i:Fin 4):b i=EuclideanSpace.basisFun (Fin 4) ℝ i:=by rfl
 simp only [bi]
 ring

theorem gram1097_gauge_density (a:ℝ) (T:(Model 4)→(Model 4)→L[ℝ](Model 4)→L[ℝ]ℝ) (y:(Model 4)):
 gg09_1048GramDensity (reframe1031Tensor (retained950NativeGauge a).symm T) y=
 gg09_1048GramDensity T ((retained950NativeGauge a).symm y) :=by
 unfold gg09_1048GramDensity
 change ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j:Fin 4=>
  T ((retained950NativeGauge a).symm y)
   ((retained950NativeGauge a).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))
   ((retained950NativeGauge a).symm (EuclideanSpace.basisFun (Fin 4) ℝ j)))))=_
 rw [gram1097_pullback_det,gauge1097_symm_det]
 have sq:axis953Sign a^2=1:=by nlinarith [axis953_sign_sq a]
 rw [sq,one_mul]
#print axioms gram1097_pullback_det
#print axioms gram1097_gauge_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306
