import P032TE08ProductTests
import P032TE08MixedEvaluation
import P032TE02CupDualBasis

/-! Concrete TE02/TE05/TE06 material consumed at the TE08 boundary:
the oriented endpoint classes, the actual cup-dual finite tensor sum,
its full product cohomology class, product-test detection and the retained
integral Euler output. No diagonal or Thom identity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE08
open TE05 TE02 TE03.OriginalSurface TE03.PureAW
open TE04.CohomologyReceiver
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "P₀" => SurfaceProduct x d n S
local notation "H1" => actualOrdinaryCohomology Σ₀ 1

def actualOrientedUnit : actualOrdinaryCohomology Σ₀ 0 :=
  (actualSurfaceD0 x d n S).symm (TE01.surfaceFundamentalClass x d n S)

def actualOrientedOmega : actualOrdinaryCohomology Σ₀ 2 :=
  (actualSurfaceD2 x d n S).symm (actualSurfacePositivePoint x d n S)

theorem actualOrientedUnit_cap : actualSurfaceD0 x d n S (actualOrientedUnit x d n S) =
    TE01.surfaceFundamentalClass x d n S := (actualSurfaceD0 x d n S).apply_symm_apply _

theorem actualOrientedOmega_cap : actualSurfaceD2 x d n S (actualOrientedOmega x d n S) =
    actualSurfacePositivePoint x d n S := (actualSurfaceD2 x d n S).apply_symm_apply _

/-- The middle term uses the actual left cup-dual basis, in the required
order v_j tensor u_j. -/
def actualMiddleDiagonalTensor : H1 ⊗[ℚ] H1 :=
  ∑ j : Fin (actualSurfaceBetti1 x d n S),
    actualSurfaceCupLeftDual x d n S j ⊗ₜ[ℚ] actualSurfaceCohomologyBasis x d n S j

def actualDiagonalCandidateCoordinates : actualOrdinaryTwoSummands x d n S :=
  (actualOrientedOmega x d n S ⊗ₜ[ℚ] actualOrientedUnit x d n S,
    (actualMiddleDiagonalTensor x d n S,
      actualOrientedUnit x d n S ⊗ₜ[ℚ] actualOrientedOmega x d n S))

/-- This is a class in the unchanged ordinary cohomology of Sigma times
Sigma, constructed by the whole actual cross-product equivalence. -/
def actualDiagonalCandidate : actualOrdinaryCohomology P₀ 2 :=
  actualOrdinaryTwoCrossProduct x d n S (actualDiagonalCandidateCoordinates x d n S)

theorem actualDiagonalCandidate_coordinates :
    (actualOrdinaryTwoCrossProduct x d n S).symm (actualDiagonalCandidate x d n S) =
      actualDiagonalCandidateCoordinates x d n S :=
  (actualOrdinaryTwoCrossProduct x d n S).symm_apply_apply _

theorem actualCupDualTrace :
    (∑ j : Fin (actualSurfaceBetti1 x d n S),
      actualSurfaceCupPairing x d n S (actualSurfaceCupLeftDual x d n S j)
        (actualSurfaceCohomologyBasis x d n S j)) = (actualSurfaceBetti1 x d n S : ℚ) := by
  simp only [actualSurfaceCupLeftDual_basis,ite_true]
  simp

theorem actualEuler_from_cup_dual_trace (N : ℕ) (hN : 3 ≤ N) :
    (actualSurfaceEulerCutoff x d n S N : ℚ) =
      2 - (∑ j : Fin (actualSurfaceBetti1 x d n S),
        actualSurfaceCupPairing x d n S (actualSurfaceCupLeftDual x d n S j)
          (actualSurfaceCohomologyBasis x d n S j)) := by
  rw [actualCupDualTrace]
  exact_mod_cast actualSurface_homological_euler x d n S N hN

/-- The literal integral CT08 output, not a newly introduced Euler premise. -/
def actualIntegralEulerReceiver (N : ℕ) (hN : 3 ≤ N) :=
  actualSurface_integral_euler x d n S N hN

/-- TE08 can identify the diagonal class only after all three genuine
product-test families are checked. The present receiving boundary provides
this equality-of-classes step on the actual product cohomology. -/
theorem actualDiagonalCandidate_eq_of_all_product_tests
    (delta : actualOrdinaryCohomology P₀ 2)
    (h20 : ∀ (a : chainProjectionImage Σ₀ 2) (b : chainProjectionImage Σ₀ 0),
      productTestFunctional Σ₀ Σ₀ (singularCohomologyTwoEquiv P₀ delta) (a ⊗ₜ[ℚ] b,(0,0)) =
      productTestFunctional Σ₀ Σ₀
        (singularCohomologyTwoEquiv P₀ (actualDiagonalCandidate x d n S)) (a ⊗ₜ[ℚ] b,(0,0)))
    (h11 : ∀ (a : chainProjectionImage Σ₀ 1) (b : chainProjectionImage Σ₀ 1),
      productTestFunctional Σ₀ Σ₀ (singularCohomologyTwoEquiv P₀ delta) (0,(a ⊗ₜ[ℚ] b,0)) =
      productTestFunctional Σ₀ Σ₀
        (singularCohomologyTwoEquiv P₀ (actualDiagonalCandidate x d n S)) (0,(a ⊗ₜ[ℚ] b,0)))
    (h02 : ∀ (a : chainProjectionImage Σ₀ 0) (b : chainProjectionImage Σ₀ 2),
      productTestFunctional Σ₀ Σ₀ (singularCohomologyTwoEquiv P₀ delta) (0,(0,a ⊗ₜ[ℚ] b)) =
      productTestFunctional Σ₀ Σ₀
        (singularCohomologyTwoEquiv P₀ (actualDiagonalCandidate x d n S)) (0,(0,a ⊗ₜ[ℚ] b))) :
    delta = actualDiagonalCandidate x d n S := by
  apply (singularCohomologyTwoEquiv P₀).injective
  exact productTestFunctional_pure_ext Σ₀ Σ₀ _ _ h20 h11 h02

#print axioms actualDiagonalCandidate
#print axioms actualDiagonalCandidate_eq_of_all_product_tests
#print axioms actualEuler_from_cup_dual_trace
#print axioms actualIntegralEulerReceiver
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE08
