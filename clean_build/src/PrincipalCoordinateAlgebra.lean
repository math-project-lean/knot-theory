import GeometryAdjointCoefficientsBase

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038Geometry
namespace P038.PrincipalCoordinateAlgebra
local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem smulRight_coordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : E4 →L[ℝ] ℝ) (v : V) :
    (∑ j : Fin 4, ξ (EuclideanSpace.basisFun (Fin 4) ℝ j) •
      (coordinateFunctional j).smulRight v) = ξ.smulRight v := by
  ext w
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  change (∑ j : Fin 4, ξ (EuclideanSpace.basisFun (Fin 4) ℝ j) *
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr w j) = ξ w
  have h := congrArg ξ ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr w)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simpa only [OrthonormalBasis.coe_toBasis,mul_comm] using h

theorem contracted_coordinates {V W X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : W →L[ℝ] X) (J : (E4 →L[ℝ] V) →L[ℝ] W) (T : Y →L[ℝ] V)
    (ξ : E4 →L[ℝ] ℝ) (y : Y) :
    (∑ j : Fin 4, ξ (EuclideanSpace.basisFun (Fin 4) ℝ j) •
      S (J ((coordinateFunctional j).smulRight (T y)))) =
      S (J (ξ.smulRight (T y))) := by
  simp_rw [← map_smul]
  rw [← map_sum,← map_sum,smulRight_coordinates]

end P038.PrincipalCoordinateAlgebra
