import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubeBlockShuffles
noncomputable section
set_option autoImplicit false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def lrAxis (b : Bool) (i : Fin 2) : Fin 4 := if b then ⟨i.val+2,by omega⟩ else ⟨i.val,by omega⟩
def planePerm (b : Bool) : Equiv.Perm (Fin 2) := if b then Equiv.swap 0 1 else 1
def localPerm (u : Shuffle22Index) (b : Bool) := planePerm (if b then u.2.2 else u.2.1)
def prefix22 (s : Fin 6) (b : Bool) (j : Fin 5) : Fin 3 :=
  let p := (interleave22 s).symm
  let l := if (p (lrAxis b 0)).val < j.val then 1 else 0
  let r := if (p (lrAxis b 1)).val < j.val then 1 else 0
  ⟨l+r, by dsimp only [l,r]; split <;> split <;> decide⟩
private theorem prefix_region : ∀ (u : Shuffle22Index) (b : Bool) (j : Fin 5) (i : Fin 2),
    ((orderedBlock22 u).symm (lrAxis b i)).val < j.val ↔ ((localPerm u b).symm i).val < (prefix22 u.1 b j).val := by decide
theorem cubeVertex_block (u : Shuffle22Index) (b : Bool) (j : Fin 5) (i : Fin 2) :
    cubeVertex 4 (orderedBlock22 u) j (lrAxis b i) = cubeVertex 2 (localPerm u b) (prefix22 u.1 b j) i := by
  change (if _ then (1:ℝ) else -1) = (if _ then 1 else -1)
  by_cases h : ((orderedBlock22 u).symm (lrAxis b i)).val < j.val
  · simp [h,(prefix_region u b j i).1 h]
  · simp [h,mt (prefix_region u b j i).2 h]
theorem actual_four_cube_is_product_simplex (u : Shuffle22Index) (t : StdSimplex ℝ (Fin 5)) (b : Bool) (i : Fin 2) :
    cubeSimplexValue 4 (orderedBlock22 u) t (lrAxis b i) = cubeSimplexValue 2 (localPerm u b) (StdSimplex.map (prefix22 u.1 b) t) i := by
  rw [←signed_cube_realization (localPerm u b),vertexMap_reindex]
  change (∑ j,t.weights j • cubeVertex 4 (orderedBlock22 u) j) (lrAxis b i) =
    (∑ j,t.weights j • cubeVertex 2 (localPerm u b) (prefix22 u.1 b j)) i
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,zero_add,add_zero,cubeVertex_block]
#print axioms actual_four_cube_is_product_simplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
