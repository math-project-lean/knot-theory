import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04PreservedOrderedBlocks
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def axis44 (b : Bool) (i : Fin 4) : Fin 8 := if b then Fin.natAdd 4 i else Fin.castAdd 4 i
def clock44 (b : Bool) (j : Fin 5) : Fin 9 := if b then ⟨4+j.val,by omega⟩ else ⟨j.val,by omega⟩
def select44 (w : permN 4 × permN 4) (b : Bool) := if b then w.2 else w.1
def blockProj44 (b : Bool) : C(V 8,V 4) :=
  ⟨fun x => WithLp.toLp 2 (fun i => x (axis44 b i)),by fun_prop⟩
def awProjected44 (π : permN 8) (b : Bool) (t : StdSimplex ℝ (Fin 5)) :=
  blockProj44 b (cubeSimplexValue 8 π (StdSimplex.map (clock44 b) t))
theorem preserved_axis44 (w : permN 4 × permN 4) (b : Bool) (i : Fin 4) :
    (blockPerm 4 4 w).symm (axis44 b i) = axis44 b ((select44 w b).symm i) := by
  apply (blockPerm 4 4 w).injective
  rw [Equiv.apply_symm_apply]
  cases b
  · change axesJoin 4 4 (Sum.inl i) = (blockPerm 4 4 w) (axesJoin 4 4 (Sum.inl (w.1.symm i)))
    simp [blockPerm,Equiv.permCongr_apply]
  · change axesJoin 4 4 (Sum.inr i) = (blockPerm 4 4 w) (axesJoin 4 4 (Sum.inr (w.2.symm i)))
    simp [blockPerm,Equiv.permCongr_apply]
theorem preserved_vertex44 (w : permN 4 × permN 4) (b : Bool) (i : Fin 4) (j : Fin 5) :
    cubeVertex 8 (blockPerm 4 4 w) (clock44 b j) (axis44 b i) = cubeVertex 4 (select44 w b) j i := by
  change (if _ then (1:ℝ) else -1) = (if _ then 1 else -1)
  rw [preserved_axis44];cases b <;> simp [axis44,clock44] <;> split <;> split <;> first | rfl | omega
theorem missed_projected44 (π : permN 8) {i : Fin 4} (h : 4 ≤ (π.symm (Fin.castAdd 4 i)).val) (t : StdSimplex ℝ (Fin 5)) :
    awProjected44 π false t i = -1 := by
  have v (j : Fin 5) : cubeVertex 8 π (clock44 false j) (axis44 false i) = -1 := by
    change (if (π.symm (Fin.castAdd 4 i)).val < j.val then (1:ℝ) else -1) = -1
    exact if_neg (by omega)
  change cubeSimplexValue 8 π (StdSimplex.map (clock44 false) t) (axis44 false i) = _
  rw [←signed_cube_realization,vertexMap_reindex]
  have ht := t.total_of_fintype
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at ht
  change t.weights 0 + (t.weights 1 + (t.weights 2 + (t.weights 3 + t.weights 4))) = 1 at ht
  simp [vertexMap,Fin.sum_univ_succ,Function.comp_def,v];linarith
theorem preserved_projected44 (w : permN 4 × permN 4) (b : Bool) (t : StdSimplex ℝ (Fin 5)) :
    awProjected44 (blockPerm 4 4 w) b t = cubeSimplexValue 4 (select44 w b) t := by
  ext i
  change cubeSimplexValue 8 _ (StdSimplex.map _ t) (axis44 b i) = cubeSimplexValue 4 _ t i
  rw [←signed_cube_realization,vertexMap_reindex,←signed_cube_realization]
  simp [vertexMap,Fin.sum_univ_succ,Function.comp_def,preserved_vertex44]
#print axioms missed_projected44
#print axioms preserved_projected44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
