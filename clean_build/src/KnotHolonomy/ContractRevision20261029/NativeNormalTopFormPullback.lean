import KnotHolonomy.ContractRevision20261020.NativeNormalCoverOrientation
import KnotHolonomy.ContractRevision20261029.NativeNormalOffAxisTest
import KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing

/-! Exact top-degree pullback for the ORIGINAL normal angle cover. The
signed factor is the original degree nu, with no absolute-value or
orientation replacement. This also applies to the actual d(test) wedge CS. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverOrientation
open KnotHolonomy.ContractRevision20261029.NativeNormalOffAxisTest
open KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing

theorem modelFourForm_linear_pullback (T : Model 4 [⋀^Fin 4]→L[ℝ] ℝ)
    (L : Model 4 →L[ℝ] Model 4) :
    T (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      L.det * T (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h := congrArg (fun A : Model 4 [⋀^Fin 4]→ₗ[ℝ] ℝ =>
    A (L.toLinearMap ∘ b)) (T.toAlternatingMap.eq_smul_basis_det b)
  change T (L.toLinearMap ∘ b) = T b * b.det (L.toLinearMap ∘ b) at h
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one] at h
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, Function.comp_def,
    b, ContinuousLinearMap.det, mul_comm] using h

theorem normalFourForm_pullback (nu : ℕ) (z : Model 4)
    (hz : normalProjection z ≠ 0) (T : Model 4 [⋀^Fin 4]→L[ℝ] ℝ) :
    T (fun i => fderiv ℝ (normalUniformizingCoordinates nu) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      (nu : ℝ) * T (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  rw [modelFourForm_linear_pullback, actualNormalUniformizing_det_fderiv nu z hz]

theorem normalScalarThreeWedge_pullback (nu : ℕ) (test : Model 4 → ℝ)
    (htest : ContDiff ℝ ∞ test) (z : Model 4) (hz : normalProjection z ≠ 0)
    (P : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) :
    scalarThreeWedge (fderiv ℝ (test ∘ normalUniformizingCoordinates nu) z)
        (P.compContinuousLinearMap (fderiv ℝ (normalUniformizingCoordinates nu) z))
        (EuclideanSpace.basisFun (Fin 4) ℝ) =
      (nu : ℝ) * scalarThreeWedge
        (fderiv ℝ test (normalUniformizingCoordinates nu z)) P
        (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  rw [normalTestPullback_fderiv nu test htest z hz, scalarThreeWedge_pullback,
    normalFourForm_pullback nu z hz]

#print axioms normalFourForm_pullback
#print axioms normalScalarThreeWedge_pullback
end KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
