import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalTwoOrientedChambers
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def squareSimplex (π : Equiv.Perm (Fin 2)) := (integralSingularSimplexEquiv 2 _).symm (originalPlaneCubeSimplex 0 1 π)
def squareEdge (π : Equiv.Perm (Fin 2)) (i : Fin 3) := integralSimplexChain 1 (((TopCat.toSSet.obj (TopCat.of (V 2))).δ i) (squareSimplex π))
theorem square_chain_expansion : cubeChain 2 (originalPlaneCubeSimplex 0 1) =
  integralSimplexChain 2 (squareSimplex 1) - integralSimplexChain 2 (squareSimplex twoSwap) := by
  classical
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ twoSwap := by
    intro h
    have h0 := DFunLike.congr_fun h (0:Fin 2)
    change (0:Fin 2) = Equiv.swap 0 1 0 at h0
    simp at h0
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1,twoSwap} := by
    symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hn,Fintype.card_perm]
  unfold cubeChain
  rw [h,Finset.sum_pair]
  · simp [squareSimplex,twoSwap,Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1),sub_eq_add_neg]
  · exact hn
theorem square_diagonal_cancels : squareEdge 1 1 = squareEdge twoSwap 1 := by
  apply congrArg (integralSimplexChain 1)
  apply (integralSingularSimplexEquiv 1 _).injective
  apply ContinuousMap.ext; intro t
  change originalPlaneCubeSimplex 0 1 1 (StdSimplex.map (1:Fin 3).succAbove t) = originalPlaneCubeSimplex 0 1 twoSwap (StdSimplex.map (1:Fin 3).succAbove t)
  simp only [originalPlaneCubeSimplex,ContinuousMap.coe_mk,zero_add,one_smul]
  rw [← signed_cube_realization,← signed_cube_realization]
  rw [vertexMap_reindex,vertexMap_reindex]
  apply congrArg (fun v => vertexMap v t)
  funext j
  fin_cases j <;> ext i <;> fin_cases i <;> norm_num [Function.comp_def,cubeVertex,twoSwap,Equiv.swap_apply_def,Fin.succAbove] <;> omega
theorem square_original_boundary : ((integralSingularChains (V 2)).d 2 1).hom (cubeChain 2 (originalPlaneCubeSimplex 0 1)) =
    squareEdge 1 0 + squareEdge 1 2 - squareEdge twoSwap 0 - squareEdge twoSwap 2 := by
  rw [square_chain_expansion,map_sub,integralSimplexChain_boundary,integralSimplexChain_boundary]
  simp only [Fin.sum_univ_succ]; change (1:ℤ) • squareEdge 1 0 + ((-1:ℤ) • squareEdge 1 1 + ((1:ℤ) • squareEdge 1 2 + 0)) - ((1:ℤ) • squareEdge twoSwap 0 + ((-1:ℤ) • squareEdge twoSwap 1 + ((1:ℤ) • squareEdge twoSwap 2 + 0))) = _
  rw [square_diagonal_cancels]; simp; abel
#print axioms square_original_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
