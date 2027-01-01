import AD011013AffineVerticesV3
import AD011013NativeChains
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
/-- Arbitrary actual affine simplex reparametrizations preserve the original smooth species. -/
theorem smooth_affine_vertices {m k : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m)
    (t : (TopCat.toSSet.obj (TopCat.of Y)).obj k)
    (v : Fin (k.unop.len + 1) → StdSimplex ℝ (Fin (m.unop.len + 1)))
    (ht : ∀ w, (TopCat.toSSetObjEquiv (TopCat.of Y) k t) w =
      (TopCat.toSSetObjEquiv (TopCat.of Y) m s) (affineSimplex v w))
    (hs : SC20Actual.hasSmoothNeighborhood I m s) :
    SC20Actual.hasSmoothNeighborhood I k t :=
  smooth_precompose I s t (affineSimplex v) (affineWeights v)
    (affineWeights v).contDiff (affineWeights_onSimplex v) ht hs

theorem native_affine_vertices {M : Type} [TopologicalSpace M] (A : NativeAtlasData M)
    {m k : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj m)
    (t : (TopCat.toSSet.obj (TopCat.of M)).obj k)
    (v : Fin (k.unop.len + 1) → StdSimplex ℝ (Fin (m.unop.len + 1)))
    (ht : ∀ w, (TopCat.toSSetObjEquiv (TopCat.of M) k t) w =
      (TopCat.toSSetObjEquiv (TopCat.of M) m s) (affineSimplex v w))
    (hs : nativeSmooth A m s) : nativeSmooth A k t :=
  native_precompose A s t (affineSimplex v) (affineWeights v)
    (affineWeights v).contDiff (affineWeights_onSimplex v) ht hs
#print axioms smooth_affine_vertices
#print axioms native_affine_vertices
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
