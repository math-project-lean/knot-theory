import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeLiteralProductSimplices
noncomputable section
set_option autoImplicit false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def aw22 (b : Bool) (j : Fin 3) : Fin 5 := if b then ⟨j.val+2,by omega⟩ else ⟨j.val,by omega⟩
def cube22Face (u : Shuffle22Index) (b : Bool) (t : StdSimplex ℝ (Fin 3)) : V 2 :=
  cubeSimplexValue 2 (localPerm u b) (StdSimplex.map (prefix22 u.1 b ∘ aw22 b) t)
theorem cube22Face_four_readback (u : Shuffle22Index) (b : Bool) (t : StdSimplex ℝ (Fin 3)) (i : Fin 2) :
    cubeSimplexValue 4 (orderedBlock22 u) (StdSimplex.map (aw22 b) t) (lrAxis b i) = cube22Face u b t i := by
  rw [actual_four_cube_is_product_simplex]
  unfold cube22Face
  apply congrArg (fun v => cubeSimplexValue 2 (localPerm u b) v i)
  apply StdSimplex.ext
  exact Finsupp.mapDomain_comp.symm
private theorem missedAxis : ∀ (u : Shuffle22Index), u.1 ≠ 0 → ∃ i : Fin 2, ∀ j : Fin 3,
    ¬ ((localPerm u false).symm i).val < (prefix22 u.1 false (aw22 false j)).val := by decide
theorem mixed_front_outside_support (u : Shuffle22Index) (hs : u.1 ≠ 0) :
    ∃ i : Fin 2, ∀ t, cube22Face u false t i = -1 := by
  obtain ⟨i,hi⟩ := missedAxis u hs
  refine ⟨i,fun t => ?_⟩
  have hv (j : Fin 3) : cubeVertex 2 (localPerm u false) (prefix22 u.1 false (aw22 false j)) i = -1 := by
    change (if _ then (1:ℝ) else -1) = -1; rw [if_neg (hi j)]
  have h : t.weights 0 + t.weights 1 + t.weights 2 = 1 := by
    have h' : (∑ j,t.weights j) = 1 := by simp
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h'
    rw [add_assoc]; exact h'
  unfold cube22Face; rw [←signed_cube_realization,vertexMap_reindex]
  simp [vertexMap,Fin.sum_univ_succ,Function.comp_def,hv]; linarith
private theorem straight_clock : ∀ (b : Bool) (j : Fin 3), prefix22 0 b (aw22 b j) = j := by decide
theorem straight_face_original (u : Shuffle22Index) (hs : u.1 = 0) (b : Bool) (t : StdSimplex ℝ (Fin 3)) :
    cube22Face u b t = cubeSimplexValue 2 (localPerm u b) t := by
  have h : prefix22 u.1 b ∘ aw22 b = id := by funext j; exact hs ▸ straight_clock b j
  simp [cube22Face,h,StdSimplex.map_id]
#print axioms mixed_front_outside_support
#print axioms cube22Face_four_readback
#print axioms straight_face_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
