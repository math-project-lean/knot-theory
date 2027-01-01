import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CurrentIntegralBasisReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every original ordered cube triangulation, without omitting degeneracies or
altering any permutation coefficient: equally valid in dimensions 2,4,8. -/
theorem rationalization_cube (k : ℕ)
    (g : Equiv.Perm (Fin k) → C(Convexity.StdSimplex ℝ (Fin (k+1)),X)) :
    fromIntegerBasis k (cubeChain k g) =
      ∑ π : Equiv.Perm (Fin k), (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ) •
        unitQ k ((integralSingularSimplexEquiv k X).symm (g π)) := by
  unfold cubeChain
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [map_zsmul,fromIntegerBasis_simplex,Int.cast_smul_eq_zsmul]
#print axioms rationalization_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
