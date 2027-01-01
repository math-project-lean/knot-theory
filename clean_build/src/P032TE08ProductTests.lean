import P032TE05OriginalSurface

/-! Actual TE08 receiving boundary: the full degree-two product class is
detected by all three families of genuine homology tensor tests. The
functional is evaluation after the original shuffle, on the original
cochain quotient, so it is not a dimension-only coordinate certificate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE08
open TE05 TE03.PureAW TE03.OriginalSurface
open TE04.CohomologyReceiver
open KnotHolonomy.Topology.SingularLoopClass

def productTestFunctional (X Y : TopCat.{0}) :
    OriginalCohomologyTwo (chainComplexQ (actualProduct X Y)) ≃ₗ[ℚ]
      Module.Dual ℚ (homologyTwoSummands X Y) :=
  (originalAWTwoPullEquiv X Y).symm.trans
    ((tensorTwoProjectionDual X Y).trans (homologyTwoImageEquiv X Y).symm.dualMap)

theorem productTestFunctional_original_shuffle (X Y : TopCat.{0})
    (a : OriginalCycleTwo (chainComplexQ (actualProduct X Y)))
    (z : homologyTwoSummands X Y) :
    productTestFunctional X Y (Submodule.Quotient.mk a) z =
      (a.val ((actualShuffleChainMap X Y).f 2
        (((homologyTwoImageEquiv X Y).symm z).val))).down := by
  change tensorTwoProjectionDual X Y
    (originalCohomologyTwoPull (actualShuffleChainMap X Y) (Submodule.Quotient.mk a))
    ((homologyTwoImageEquiv X Y).symm z) = _
  have h : originalCohomologyTwoPull (actualShuffleChainMap X Y) (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (originalPullCyclesTwo (actualShuffleChainMap X Y) a) := rfl
  rw [h]
  exact originalTwoProjectionRationalDualOfContraction_mk (awTotalComplex X Y)
    (homologyTensorTwoContraction X Y)
    (originalPullCyclesTwo (actualShuffleChainMap X Y) a)
    ((homologyTwoImageEquiv X Y).symm z)

theorem productTestFunctional_pure_ext (X Y : TopCat.{0})
    (a b : OriginalCohomologyTwo (chainComplexQ (actualProduct X Y)))
    (h20 : ∀ (u : chainProjectionImage X 2) (v : chainProjectionImage Y 0),
      productTestFunctional X Y a (u ⊗ₜ[ℚ] v,(0,0)) =
        productTestFunctional X Y b (u ⊗ₜ[ℚ] v,(0,0)))
    (h11 : ∀ (u : chainProjectionImage X 1) (v : chainProjectionImage Y 1),
      productTestFunctional X Y a (0,(u ⊗ₜ[ℚ] v,0)) =
        productTestFunctional X Y b (0,(u ⊗ₜ[ℚ] v,0)))
    (h02 : ∀ (u : chainProjectionImage X 0) (v : chainProjectionImage Y 2),
      productTestFunctional X Y a (0,(0,u ⊗ₜ[ℚ] v)) =
        productTestFunctional X Y b (0,(0,u ⊗ₜ[ℚ] v))) : a = b := by
  apply (productTestFunctional X Y).injective
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    exact h20
  · apply LinearMap.prod_ext
    · apply TensorProduct.ext'
      exact h11
    · apply TensorProduct.ext'
      exact h02

theorem productTestFunctional_cross (X Y : TopCat.{0})
    [∀ n, FiniteDimensional ℚ ((chainComplexQ X).homology n)]
    [∀ n, FiniteDimensional ℚ ((chainComplexQ Y).homology n)]
    (a : originalTwoCohomologySummands X Y) :
    productTestFunctional X Y (originalFullTwoCrossProduct X Y a) =
      originalTwoSummandsDual X Y a := by
  change (homologyTwoImageEquiv X Y).symm.dualMap
    (tensorTwoProjectionDual X Y ((originalAWTwoPullEquiv X Y).symm
      (originalAWTwoPullEquiv X Y (originalTensorTwoCrossEquiv X Y a)))) = _
  rw [LinearEquiv.symm_apply_apply]
  change (homologyTwoImageEquiv X Y).symm.dualMap
    (tensorTwoProjectionDual X Y ((tensorTwoProjectionDual X Y).symm
      ((homologyTwoImageEquiv X Y).dualMap (originalTwoSummandsDual X Y a)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (homologyTwoImageEquiv X Y).dualMap.symm_apply_apply _

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

/-- The TE08 invocation uses the same original Raw and every cross-product
summand produced by TE05; actual surface finiteness comes from TE02. -/
theorem actualProductTests_on_full_cross (a : originalTwoCohomologySummands Σ₀ Σ₀) :
    productTestFunctional Σ₀ Σ₀ (actualFullTwoCrossProduct x d n S a) =
      (by
        letI : ∀ q, FiniteDimensional ℚ ((chainComplexQ Σ₀).homology q) :=
          surface_chainHomology_finite x d n S
        exact originalTwoSummandsDual Σ₀ Σ₀ a) := by
  letI : ∀ q, FiniteDimensional ℚ ((chainComplexQ Σ₀).homology q) :=
    surface_chainHomology_finite x d n S
  exact productTestFunctional_cross Σ₀ Σ₀ a

#print axioms productTestFunctional_pure_ext
#print axioms productTestFunctional_original_shuffle
#print axioms actualProductTests_on_full_cross
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE08
