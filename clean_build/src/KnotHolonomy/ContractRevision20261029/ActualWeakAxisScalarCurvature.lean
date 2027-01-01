import KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlVector
import KnotHolonomy.ContractRevision20261029.ActualWeakAxisLowerTerms

/-! The same physical curvature minus the same reference curvature is
the two-dimensional weak exterior derivative of the actual weak
connection's first diagonal coefficient. The CP035 algebraic scalar
cancellations apply through the newly derived weak-connection isotropy.
No smoothness, trace, or exterior-derivative conclusion is an input. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.ActualWeakAxisScalarCurvature

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionWeakCurl
open KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlVector
open KnotHolonomy.ContractRevision20261029.ActualWeakAxisLowerTerms
open KnotHolonomy.ContractRevision20261029.ActualAxisScalarDifferential

private theorem original_axis_normal_zero (x : Model 2) :
    normalProjection (axisCoordinates x) = 0 := by
  ext k
  fin_cases k <;> simp [normalProjection, axisCoordinates, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem original_tangent_basis_normal_zero (i : Fin 2) :
    normalProjection (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i)) = 0 := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [normalProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

def actualAxisWeakScalarConnection
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (i : Fin 2) (x : Model 2) : ℝ :=
  firstImaginary (actualConnectionCoverContinuousTensor S hS s a (axisCoordinates x)
    (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i)))

theorem actualConnectionContinuousCurlVector_axis_first
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 2) (x : Model 2)
    (hx : axisCoordinates x ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    firstImaginary (actualConnectionContinuousCurlVector S hS s u
      (Fin.castAdd 2 i) (Fin.castAdd 2 j) (axisCoordinates x)) =
      firstImaginary (actualNormalCurvature S hS u s (axisCoordinates x)
        ![EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i),
          EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j)]) -
      firstImaginary (recoveredCoverTensor (referenceCoverCoefficients S hS s)
        (axisCoordinates x)
        ![EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i),
          EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j)]) := by
  have haxis := original_axis_normal_zero x
  have hi := original_tangent_basis_normal_zero i
  have hj := original_tangent_basis_normal_zero j
  have hq := actualWeakConnection_axis_quadratic_zero S hS h0 hhalf s u.val
    (axisCoordinates x) hx haxis
    (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i))
    (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j)) hi hj
  have hBi := actualWeakConnection_axis_reference_scalar_zero S hS h0 hhalf s u.val
    (axisCoordinates x) hx haxis
    (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i))
    (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j)) hj
  have hBj := actualWeakConnection_axis_reference_scalar_zero S hS h0 hhalf s u.val
    (axisCoordinates x) hx haxis
    (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j))
    (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i)) hi
  unfold actualConnectionContinuousCurlVector
  dsimp only
  rw [hq]
  simp only [map_sub, map_add, map_zero, hBi, hBj, sub_zero, add_zero]

/-- The genuine weak two-dimensional exterior derivative on the same
axis, for every smooth compact test supported in the original source.
Only the original noncentral parameter range is used for the actual
isotropy cancellations. The reference contribution is retained exactly.
-/
theorem actualWeakAxisScalarCurvature_test_identity
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 2) (φ : Model 2 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ)
    (hsub : ∀ x ∈ tsupport φ,
      axisCoordinates x ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ x,
      (firstImaginary (actualNormalCurvature S hS u s (axisCoordinates x)
        ![EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i),
          EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j)]) -
       firstImaginary (recoveredCoverTensor (referenceCoverCoefficients S hS s)
        (axisCoordinates x)
        ![EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i),
          EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j)])) * φ x +
      actualAxisWeakScalarConnection S hS s u.val j x *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ i) -
      actualAxisWeakScalarConnection S hS s u.val i x *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ j)) = 0 := by
  calc
    _ = ∫ x, firstImaginary (actualAxisCurlResidual S hS s u i j φ x) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport φ
      · have hC := actualConnectionContinuousCurlVector_axis_first S hS h0 hhalf
          s u i j x (hsub x hx)
        simp only [actualAxisCurlResidual, map_sub, map_add, map_smul, smul_eq_mul,
          actualAxisWeakScalarConnection, hC]
        ring
      · simp [actualAxisCurlResidual, image_eq_zero_of_notMem_tsupport hx,
          fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
    _ = 0 := actualAxisCurlResidual_linear_test S hS s u i j firstImaginary
      φ hφ hcompact hsub

#print axioms actualConnectionContinuousCurlVector_axis_first
#print axioms actualWeakAxisScalarCurvature_test_identity

end KnotHolonomy.ContractRevision20261029.ActualWeakAxisScalarCurvature
end
