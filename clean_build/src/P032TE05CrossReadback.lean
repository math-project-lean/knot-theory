import P032TE05CocycleReadback

/-! Literal original AW readback of the entire three-summand degree-two isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open TE04.CohomologyReceiver TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

/-- Restriction of any scalar functional to a tensor-image coordinate.
Keeping the functional abstract avoids expanding the native tensor lift. -/
theorem homologyTensorImage_coordinate_value (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : LinearMap.range (homologyTensorPTotal X Y n).hom)
    (f : awTarget X Y b.1.1 b.1.2 →ₗ[ℚ] ℚ) :
    f (TensorRange.inclusion (chainHomologyPart (chainComplexQ X) b.1.1)
      (chainHomologyPart (chainComplexQ Y) b.1.2)
      (homologyTensorImageEquiv X Y n z b)) = f (awTotalComponent X Y n b z.val) := by
  have h := homologyTensorImageEquiv_coordinate_inclusion X Y n z b
  exact congrArg (fun t : awTarget X Y b.1.1 b.1.2 => f t) h

variable (X Y : TopCat.{0})
  [∀ n, FiniteDimensional ℚ ((chainComplexQ X).homology n)]
  [∀ n, FiniteDimensional ℚ ((chainComplexQ Y).homology n)]

theorem originalTensorTwoCrossEquiv_20
    (a : TE06.RationalFunctional X 2) (b : TE06.RationalFunctional Y 0)
    (ha : TE06.OriginalRationalCocycle X 2 a) (hb : TE06.OriginalRationalCocycle Y 0 b) :
    originalTensorTwoCrossEquiv X Y
      (rationalCohomologyClass (chainComplexQ X) 2 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) 0 b hb,(0,0)) =
      (originalTwoQuotientEquiv (awTotalComplex X Y)).symm
        (originalTensorCocycleClass X Y 2 0 a b ha hb) := by
  apply (tensorTwoProjectionDual X Y).injective
  refine (tensorTwoProjectionDual_cross X Y _).trans ?_
  apply LinearMap.ext
  intro z
  conv_rhs =>
    unfold originalTensorCocycleClass
    rw [tensorTwoProjectionDual_originalClass]
  change originalTwoSummandsDual X Y _ (homologyTwoImageEquiv X Y z) = _
  rw [originalTwoSummandsDual_20_eval]
  rw [originalTensorFactorDual_rational_tmul]
  simp only [homologyTwoImageEquiv,LinearEquiv.trans_apply,
    homologyTwoCoordinatesEquiv_apply,LinearMap.comp_apply,TE06.originalTensorPairing]
  exact homologyTensorImage_coordinate_value X Y 2 ⟨(2,0),rfl⟩ z
    (TE06.tensorRationalFunctional X Y 2 0 a b)

theorem originalTensorTwoCrossEquiv_11
    (a : TE06.RationalFunctional X 1) (b : TE06.RationalFunctional Y 1)
    (ha : TE06.OriginalRationalCocycle X 1 a) (hb : TE06.OriginalRationalCocycle Y 1 b) :
    originalTensorTwoCrossEquiv X Y
      (0,(rationalCohomologyClass (chainComplexQ X) 1 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) 1 b hb,0)) =
      (originalTwoQuotientEquiv (awTotalComplex X Y)).symm
        (originalTensorCocycleClass X Y 1 1 a b ha hb) := by
  apply (tensorTwoProjectionDual X Y).injective
  refine (tensorTwoProjectionDual_cross X Y _).trans ?_
  apply LinearMap.ext
  intro z
  conv_rhs =>
    unfold originalTensorCocycleClass
    rw [tensorTwoProjectionDual_originalClass]
  change originalTwoSummandsDual X Y _ (homologyTwoImageEquiv X Y z) = _
  rw [originalTwoSummandsDual_11_eval]
  rw [originalTensorFactorDual_rational_tmul]
  simp only [homologyTwoImageEquiv,LinearEquiv.trans_apply,
    homologyTwoCoordinatesEquiv_apply,LinearMap.comp_apply,TE06.originalTensorPairing]
  exact homologyTensorImage_coordinate_value X Y 2 ⟨(1,1),rfl⟩ z
    (TE06.tensorRationalFunctional X Y 1 1 a b)

theorem originalTensorTwoCrossEquiv_02
    (a : TE06.RationalFunctional X 0) (b : TE06.RationalFunctional Y 2)
    (ha : TE06.OriginalRationalCocycle X 0 a) (hb : TE06.OriginalRationalCocycle Y 2 b) :
    originalTensorTwoCrossEquiv X Y
      (0,(0,rationalCohomologyClass (chainComplexQ X) 0 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) 2 b hb)) =
      (originalTwoQuotientEquiv (awTotalComplex X Y)).symm
        (originalTensorCocycleClass X Y 0 2 a b ha hb) := by
  apply (tensorTwoProjectionDual X Y).injective
  refine (tensorTwoProjectionDual_cross X Y _).trans ?_
  apply LinearMap.ext
  intro z
  conv_rhs =>
    unfold originalTensorCocycleClass
    rw [tensorTwoProjectionDual_originalClass]
  change originalTwoSummandsDual X Y _ (homologyTwoImageEquiv X Y z) = _
  rw [originalTwoSummandsDual_02_eval]
  rw [originalTensorFactorDual_rational_tmul]
  simp only [homologyTwoImageEquiv,LinearEquiv.trans_apply,
    homologyTwoCoordinatesEquiv_apply,LinearMap.comp_apply,TE06.originalTensorPairing]
  exact homologyTensorImage_coordinate_value X Y 2 ⟨(0,2),rfl⟩ z
    (TE06.tensorRationalFunctional X Y 0 2 a b)

/-- The (2,0) summand is the literal original AW external cocycle. -/
theorem originalFullTwoCrossProduct_20
    (a : TE06.RationalFunctional X 2) (b : TE06.RationalFunctional Y 0)
    (ha : TE06.OriginalRationalCocycle X 2 a) (hb : TE06.OriginalRationalCocycle Y 0 b) :
    originalFullTwoCrossProduct X Y
      (rationalCohomologyClass (chainComplexQ X) 2 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) 0 b hb,(0,0)) =
      originalRawCrossCocycleClass X Y 2 0 a b ha hb := by
  rw [originalFullTwoCrossProduct_AW,originalTensorTwoCrossEquiv_20]
  rfl

/-- The (1,1) summand is the literal original AW external cocycle. -/
theorem originalFullTwoCrossProduct_11
    (a : TE06.RationalFunctional X 1) (b : TE06.RationalFunctional Y 1)
    (ha : TE06.OriginalRationalCocycle X 1 a) (hb : TE06.OriginalRationalCocycle Y 1 b) :
    originalFullTwoCrossProduct X Y
      (0,(rationalCohomologyClass (chainComplexQ X) 1 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) 1 b hb,0)) =
      originalRawCrossCocycleClass X Y 1 1 a b ha hb := by
  rw [originalFullTwoCrossProduct_AW,originalTensorTwoCrossEquiv_11]
  rfl

/-- The (0,2) summand is the literal original AW external cocycle. -/
theorem originalFullTwoCrossProduct_02
    (a : TE06.RationalFunctional X 0) (b : TE06.RationalFunctional Y 2)
    (ha : TE06.OriginalRationalCocycle X 0 a) (hb : TE06.OriginalRationalCocycle Y 2 b) :
    originalFullTwoCrossProduct X Y
      (0,(0,rationalCohomologyClass (chainComplexQ X) 0 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) 2 b hb)) =
      originalRawCrossCocycleClass X Y 0 2 a b ha hb := by
  rw [originalFullTwoCrossProduct_AW,originalTensorTwoCrossEquiv_02]
  rfl

#print axioms originalFullTwoCrossProduct_20
#print axioms originalFullTwoCrossProduct_11
#print axioms originalFullTwoCrossProduct_02

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
