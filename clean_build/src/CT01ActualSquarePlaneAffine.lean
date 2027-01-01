import CT01ActualPlaneMarkTransport
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open scoped unitInterval BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSquarePlaneAffine
open CT01ActualOrientationChartSeed CT01ActualPlaneCubeMark CT01ActualPlaneMarkTransport
open CT01OriginalIntegralClockRectangle CT01OutgoingSameSeamSupportedChain
open KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => unitInterval × unitInterval

def planeSquareAffine : C(Q,E) :=
  ⟨fun p => (2*p.1.val - 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (2*p.2.val - 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1, by fun_prop⟩

private def twoSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private def squareSimplex (π : Equiv.Perm (Fin 2)) :=
  (integralSingularSimplexEquiv 2 E).symm (originalPlaneCubeSimplex 0 1 π)

private theorem square_chain_expansion : cubeChain 2 (originalPlaneCubeSimplex 0 1) =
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

private theorem symm_one_two (i : Fin 2) : (1 : Equiv.Perm (Fin 2)).symm i = i := rfl

/-- The literal clock-first (u,v) rectangle uses the exact original ordered-plane
unit cube, with one positive and one negative simplex in original order. -/
theorem exact_native_rectangle_is_ordered_plane_cube :
    rectangleZ planeSquareAffine = cubeChain 2 (originalPlaneCubeSimplex 0 1) := by
  rw [square_chain_expansion]
  unfold rectangleZ rectangleTriangle
  congr 1
  · rw [vertexSimplex, simplexSquare_B]
    apply congrArg (integralSimplexChain 2)
    apply (integralSingularSimplexEquiv 2 E).injective
    apply ContinuousMap.ext
    intro t
    simp only [squareSimplex, Equiv.apply_symm_apply]
    change planeSquareAffine (KnotHolonomy.Topology.SingularLoopClass.triangleSquareB t) =
      originalPlaneCubeSimplex 0 1 1 t
    let a := t.weights 0
    let b := t.weights 1
    let c := t.weights 2
    have h : a + b + c = 1 := by
      have h := t.total_of_fintype
      have h1 : Fin.succ (0:Fin 2) = (1:Fin 3) := by decide
      have h2 : Fin.succ (Fin.succ (0:Fin 1)) = (2:Fin 3) := by decide
      simpa only [a,b,c,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc,h1,h2] using h
    dsimp [a,b,c] at h
    ext i
    fin_cases i
    · change (planeSquareAffine (KnotHolonomy.Topology.SingularLoopClass.triangleSquareB t)) 0 = _
      simp [planeSquareAffine, KnotHolonomy.Topology.SingularLoopClass.triangleSquareB,
        originalPlaneCubeSimplex,cubeSimplexValue,Fin.sum_univ_succ,cubeVertex,symm_one_two]
      change 2*(t.weights 1+t.weights 2)-1 = -t.weights 0+(t.weights 1+t.weights 2)
      linarith [h]
    · change (planeSquareAffine (KnotHolonomy.Topology.SingularLoopClass.triangleSquareB t)) 1 = _
      simp [planeSquareAffine, KnotHolonomy.Topology.SingularLoopClass.triangleSquareB,
        originalPlaneCubeSimplex,cubeSimplexValue,Fin.sum_univ_succ,cubeVertex,symm_one_two]
      change 2*t.weights 2-1 = -t.weights 0+(-t.weights 1+t.weights 2)
      linarith [h]
  · rw [vertexSimplex, simplexSquare_A]
    apply congrArg (integralSimplexChain 2)
    apply (integralSingularSimplexEquiv 2 E).injective
    apply ContinuousMap.ext
    intro t
    simp only [squareSimplex, Equiv.apply_symm_apply]
    change planeSquareAffine (KnotHolonomy.Topology.SingularLoopClass.triangleSquareA t) =
      originalPlaneCubeSimplex 0 1 twoSwap t
    let a := t.weights 0
    let b := t.weights 1
    let c := t.weights 2
    have h : a + b + c = 1 := by
      have h := t.total_of_fintype
      have h1 : Fin.succ (0:Fin 2) = (1:Fin 3) := by decide
      have h2 : Fin.succ (Fin.succ (0:Fin 1)) = (2:Fin 3) := by decide
      simpa only [a,b,c,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc,h1,h2] using h
    dsimp [a,b,c] at h
    ext i
    fin_cases i
    · change (planeSquareAffine (KnotHolonomy.Topology.SingularLoopClass.triangleSquareA t)) 0 = _
      simp [planeSquareAffine, KnotHolonomy.Topology.SingularLoopClass.triangleSquareA,
        originalPlaneCubeSimplex,cubeSimplexValue,Fin.sum_univ_succ,cubeVertex,twoSwap,Equiv.swap_apply_def]
      change 2*t.weights 2-1 = -t.weights 0+(-t.weights 1+t.weights 2)
      linarith [h]
    · change (planeSquareAffine (KnotHolonomy.Topology.SingularLoopClass.triangleSquareA t)) 1 = _
      simp [planeSquareAffine, KnotHolonomy.Topology.SingularLoopClass.triangleSquareA,
        originalPlaneCubeSimplex,cubeSimplexValue,Fin.sum_univ_succ,cubeVertex,twoSwap,Equiv.swap_apply_def]
      change 2*(t.weights 1+t.weights 2)-1 = -t.weights 0+(t.weights 1+t.weights 2)
      linarith [h]
#print axioms exact_native_rectangle_is_ordered_plane_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSquarePlaneAffine
