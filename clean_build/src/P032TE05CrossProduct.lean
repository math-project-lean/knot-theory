import P032TE05TensorCohomology
import P032TE05OriginalProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalEquivalenceAssembly
import Mathlib.LinearAlgebra.Contraction

/-! The full actual degree-two cross-product equivalence. Its arrows are
dual restriction to the constructed homology summands followed by the
unchanged original Alexander--Whitney pullback. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open TE04.CohomologyReceiver TE04.NormalizedProduct TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

def originalAWTwoPullEquiv (X Y : TopCat.{0}) :
    OriginalCohomologyTwo (awTotalComplex X Y) ≃ₗ[ℚ]
      OriginalCohomologyTwo (chainComplexQ (actualProduct X Y)) := by
  let h := original_actual_two_pullback_equivalence
    (actualAWChainMap X Y) (actualShuffleChainMap X Y)
    (originalProductHomotopy X Y) (originalTensorRawHomotopy X Y)
  exact LinearEquiv.ofLinear
    (originalCohomologyTwoPull (actualAWChainMap X Y))
    (originalCohomologyTwoPull (actualShuffleChainMap X Y))
    h.on_source h.on_target

def tensorTwoProjectionDual (X Y : TopCat.{0}) :
    OriginalCohomologyTwo (awTotalComplex X Y) ≃ₗ[ℚ]
      Module.Dual ℚ (LinearMap.range (homologyTensorPTotal X Y 2).hom) :=
  originalTwoProjectionRationalDualOfContraction (awTotalComplex X Y)
    (homologyTensorTwoContraction X Y)

def dualThreeSummands (A B C : Type) [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] :
    (Module.Dual ℚ A × (Module.Dual ℚ B × Module.Dual ℚ C)) ≃ₗ[ℚ]
      Module.Dual ℚ (A × (B × C)) :=
  ((LinearEquiv.refl ℚ (Module.Dual ℚ A)).prodCongr
    (Module.dualProdDualEquivDual ℚ B C)).trans
      (Module.dualProdDualEquivDual ℚ A (B × C))

def originalTensorFactorDual (X Y : TopCat.{0}) (p q : ℕ)
    [FiniteDimensional ℚ ((chainComplexQ X).homology p)]
    [FiniteDimensional ℚ ((chainComplexQ Y).homology q)] :
    originalCohomology (chainComplexQ X) p ⊗[ℚ] originalCohomology (chainComplexQ Y) q ≃ₗ[ℚ]
      Module.Dual ℚ (chainProjectionImage X p ⊗[ℚ] chainProjectionImage Y q) := by
  letI := chainProjection_finiteDimensional (chainComplexQ X) p
  letI := chainProjection_finiteDimensional (chainComplexQ Y) q
  exact (TensorProduct.congr
    (originalProjectionRationalDual (chainComplexQ X) p)
    (originalProjectionRationalDual (chainComplexQ Y) q)).trans
      (TensorProduct.dualDistribEquiv ℚ (chainProjectionImage X p) (chainProjectionImage Y q))

abbrev originalTwoCohomologySummands (X Y : TopCat.{0}) :=
  (originalCohomology (chainComplexQ X) 2 ⊗[ℚ] originalCohomology (chainComplexQ Y) 0) ×
    ((originalCohomology (chainComplexQ X) 1 ⊗[ℚ] originalCohomology (chainComplexQ Y) 1) ×
      (originalCohomology (chainComplexQ X) 0 ⊗[ℚ] originalCohomology (chainComplexQ Y) 2))

variable (X Y : TopCat.{0})
  [∀ n, FiniteDimensional ℚ ((chainComplexQ X).homology n)]
  [∀ n, FiniteDimensional ℚ ((chainComplexQ Y).homology n)]

/-- Actual cohomology factors, sent by their tensor evaluation functionals. -/
def originalTwoSummandsDual :
    originalTwoCohomologySummands X Y ≃ₗ[ℚ] Module.Dual ℚ (homologyTwoSummands X Y) :=
  ((originalTensorFactorDual X Y 2 0).prodCongr
    ((originalTensorFactorDual X Y 1 1).prodCongr (originalTensorFactorDual X Y 0 2))).trans
      (dualThreeSummands _ _ _)

def originalTensorTwoCrossEquiv :
    originalTwoCohomologySummands X Y ≃ₗ[ℚ] OriginalCohomologyTwo (awTotalComplex X Y) :=
  (originalTwoSummandsDual X Y).trans
    ((homologyTwoImageEquiv X Y).dualMap.trans (tensorTwoProjectionDual X Y).symm)

/-- The entire degree-two cross product: all three summands, with the
literal original AW chain map and its proved shuffle inverse. -/
def originalFullTwoCrossProduct :
    originalTwoCohomologySummands X Y ≃ₗ[ℚ]
      OriginalCohomologyTwo (chainComplexQ (actualProduct X Y)) :=
  (originalTensorTwoCrossEquiv X Y).trans (originalAWTwoPullEquiv X Y)

theorem originalFullTwoCrossProduct_AW (z : originalTwoCohomologySummands X Y) :
    originalFullTwoCrossProduct X Y z =
      originalCohomologyTwoPull (actualAWChainMap X Y) (originalTensorTwoCrossEquiv X Y z) := rfl

theorem originalFullTwoCrossProduct_bijective :
    Function.Bijective (originalFullTwoCrossProduct X Y) :=
  (originalFullTwoCrossProduct X Y).bijective

#print axioms originalFullTwoCrossProduct
#print axioms originalFullTwoCrossProduct_AW
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
