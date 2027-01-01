import KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateVolume

/-! The original measure-preserving coordinate split as a continuous
linear equivalence, with normal coordinates first. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateVolume
namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateVolume
/-- The inverse is the actual original ordered axis-plus-normal inclusion. -/
theorem normalCoordinateSplit_symm_apply (p : Model 2 × Model 2) :
    normalCoordinateSplit.symm p = axisCoordinates p.1 + normalInclusion p.2 := by
  apply normalCoordinateSplit.injective
  rw [normalCoordinateSplit.apply_symm_apply, normalCoordinateSplit_apply]
  ext j <;> fin_cases j <;>
    simp [baseCoordinates, axisCoordinates, normalInclusion, normalProjection,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- No normalization constant is lost: the four-dimensional Euclidean
volume is exactly the product of the two original Euclidean volumes. -/
theorem normalCoordinateSplit_measurePreserving :
    MeasurePreserving normalCoordinateSplit volume (volume.prod volume) :=
  (normalCoordinateSplitIsometry.measurePreserving).trans
    (WithLp.volume_preserving_ofLp (Model 2) (Model 2))
end KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateVolume

namespace KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit

/-- The already verified original coordinate split, with normal
coordinates first, packaged as a continuous linear equivalence. -/
def normalFirstSplit : Model 4 ≃L[ℝ] Model 2 × Model 2 :=
  (normalCoordinateSplitIsometry.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Model 2) (Model 2))).trans
      (ContinuousLinearEquiv.prodComm ℝ (Model 2) (Model 2))

theorem normalFirstSplit_apply (z : Model 4) :
    normalFirstSplit z = (normalProjection z, baseCoordinates z) := by
  change (normalCoordinateSplit z).swap = _
  rw [normalCoordinateSplit_apply]
  rfl

theorem normalFirstSplit_symm_apply (p : Model 2 × Model 2) :
    normalFirstSplit.symm p = axisCoordinates p.2 + normalInclusion p.1 := by
  change normalCoordinateSplit.symm p.swap = _
  rw [normalCoordinateSplit_symm_apply]
  rfl

theorem normalFirstSplit_measurePreserving :
    MeasurePreserving normalFirstSplit (volume : Measure (Model 4)) volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.comp normalCoordinateSplit_measurePreserving

theorem normalFirstSplit_tangent_basis (i : Fin 2) :
    normalFirstSplit (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i)) =
      (0, EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [normalFirstSplit_apply]
  ext k <;> fin_cases i <;> fin_cases k <;>
    simp [normalProjection, baseCoordinates, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]

theorem normalFirstSplit_test_fderiv
    (η : Model 2 × Model 2 → ℝ) (hη : ContDiff ℝ ∞ η)
    (z : Model 4) (i : Fin 2) :
    fderiv ℝ (fun z => η (normalFirstSplit z)) z
        (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i)) =
      fderiv ℝ η (normalFirstSplit z) (0, EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have h := ((hη.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
    normalFirstSplit.toContinuousLinearMap.hasFDerivAt).fderiv
  have heval := congrArg (fun A => A (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i))) h
  change fderiv ℝ (fun z => η (normalFirstSplit z)) z
      (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i)) =
    fderiv ℝ η (normalFirstSplit z)
      (normalFirstSplit (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i))) at heval
  rw [normalFirstSplit_tangent_basis] at heval
  exact heval

#print axioms normalFirstSplit_measurePreserving
#print axioms normalFirstSplit_test_fderiv
end KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
end
