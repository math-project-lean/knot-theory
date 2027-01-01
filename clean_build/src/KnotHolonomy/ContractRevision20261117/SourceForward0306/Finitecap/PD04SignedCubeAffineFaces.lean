import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualTwoCubeSupport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def vertexMap {n d : ℕ} (v : Fin (n+1) → V d) : C(StdSimplex ℝ (Fin (n+1)),V d) :=
  ⟨fun t => ∑ j,t.weights j • v j,continuous_finset_sum _ (fun j _ => (StdSimplex.continuous_weights_apply ℝ j).smul continuous_const)⟩
theorem vertexMap_reindex {m n d : ℕ} (v : Fin (n+1) → V d) (f : Fin (m+1) → Fin (n+1))
    (t : StdSimplex ℝ (Fin (m+1))) : vertexMap v (StdSimplex.map f t) = vertexMap (v ∘ f) t := by
  change (∑ j,(t.weights.mapDomain f) j • v j) = ∑ i,t.weights i • v (f i)
  calc
    _ = (t.weights.mapDomain f).sum (fun j a => a • v j) := (Finsupp.sum_fintype (t.weights.mapDomain f) (fun j a => a • v j) (fun j => zero_smul ℝ (v j))).symm
    _ = t.weights.sum (fun i a => a • v (f i)) := Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    _ = _ := Finsupp.sum_fintype t.weights (fun i a => a • v (f i)) (fun i => zero_smul ℝ (v (f i)))
def simplexOfVertices {n d : ℕ} (v : Fin (n+1) → V d) : integralSingularSimplex n (V d) :=
  (integralSingularSimplexEquiv n _).symm (vertexMap v)
theorem simplexOfVertices_face {n d : ℕ} (v : Fin (n+2) → V d) (i : Fin (n+2)) :
    ((TopCat.toSSet.obj (TopCat.of (V d))).δ i) (simplexOfVertices v) = simplexOfVertices (v ∘ i.succAbove) := by
  apply (integralSingularSimplexEquiv n _).injective
  apply ContinuousMap.ext; intro t
  exact vertexMap_reindex v i.succAbove t
theorem signed_cube_realization {d : ℕ} (π : Equiv.Perm (Fin d)) (t : StdSimplex ℝ (Fin (d+1))) :
    vertexMap (cubeVertex d π) t = cubeSimplexValue d π t := rfl
#print axioms simplexOfVertices_face
#print axioms signed_cube_realization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
