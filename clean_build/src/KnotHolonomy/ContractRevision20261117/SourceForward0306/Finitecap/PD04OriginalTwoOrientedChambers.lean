import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04SignedCubeAffineFaces
noncomputable section
set_option autoImplicit false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
private theorem symm_one_two (i : Fin 2) : (1 : Equiv.Perm (Fin 2)).symm i = i := rfl
def twoSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def triangleDet (π : Equiv.Perm (Fin 2)) : ℝ :=
  let v := cubeVertex 2 π
  (v 1 0 - v 0 0)*(v 2 1 - v 0 1) - (v 1 1 - v 0 1)*(v 2 0 - v 0 0)
theorem two_oriented_determinants : triangleDet 1 = 4 ∧ triangleDet twoSwap = -4 := by
  constructor <;> norm_num [triangleDet,cubeVertex,twoSwap,Equiv.swap_apply_def,symm_one_two]
theorem two_chamber_coordinates (t : StdSimplex ℝ (Fin 3)) :
    originalPlaneCubeSimplex 0 1 (1 : Equiv.Perm (Fin 2)) t 0 - originalPlaneCubeSimplex 0 1 1 t 1 = 2*t.weights 1 ∧
    originalPlaneCubeSimplex 0 1 twoSwap t 0 - originalPlaneCubeSimplex 0 1 twoSwap t 1 = -(2*t.weights 1) := by
  constructor <;> simp [originalPlaneCubeSimplex,cubeSimplexValue,Fin.sum_univ_succ,cubeVertex,twoSwap,Equiv.swap_apply_def,symm_one_two] <;> ring
#print axioms two_oriented_determinants
#print axioms two_chamber_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
