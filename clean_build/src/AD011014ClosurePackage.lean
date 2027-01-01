import AD011014PrismMembershipV2
import AD011014Barycentric
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
open SC20Actual AD01Reentry1013
/-- No species is chosen: all clauses concern the original SC20 smooth predicate. -/
def SmoothClosure : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y],
  (∀ {m k : SimplexCategoryᵒᵖ} (f : m ⟶ k) (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m),
    hasSmoothNeighborhood I m s → hasSmoothNeighborhood I k ((TopCat.toSSet.obj (TopCat.of Y)).map f s)) ∧
  (∀ {m k : SimplexCategoryᵒᵖ} (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m)
    (v : Fin (k.unop.len+1) → StdSimplex ℝ (Fin (m.unop.len+1))),
    hasSmoothNeighborhood I m s → hasSmoothNeighborhood I k (affineSingular s v)) ∧
  (∀ {k : ℕ} (h : C(Prism k,Y)), smoothPrismNeighborhood I h → ∀ i : Fin (k+1),
    hasSmoothNeighborhood I (Opposite.op ⦋k+1⦌) (prismSingular h i))

theorem smoothClosure : SmoothClosure := by
  intro E _ _ H _ I Y _ _
  refine ⟨?_,?_,?_⟩
  · intro m k f s hs
    exact (smoothSingularSubcomplex I).map f hs
  · intro m k s v hs
    exact smooth_affine_vertices I s _ v (affineSingular_apply s v) hs
  · exact smooth_prism_membership I

def NativeClosure : Prop := ∀ {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y),
  (∀ {m k : SimplexCategoryᵒᵖ} (f : m ⟶ k) (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m),
    nativeSmooth A m s → nativeSmooth A k ((TopCat.toSSet.obj (TopCat.of Y)).map f s)) ∧
  (∀ {m k : SimplexCategoryᵒᵖ} (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m)
    (v : Fin (k.unop.len+1) → StdSimplex ℝ (Fin (m.unop.len+1))),
    nativeSmooth A m s → nativeSmooth A k (affineSingular s v)) ∧
  (∀ {k : ℕ} (h : C(Prism k,Y)), nativePrismSmooth A h → ∀ i : Fin (k+1),
    nativeSmooth A (Opposite.op ⦋k+1⦌) (prismSingular h i)) ∧
  (∀ p q, (nativeChainInclusion A).f p ≫
    ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex rationalCoeff).d p q =
    ((nativeSingular A : SSet.{0}).chainComplex rationalCoeff).d p q ≫ (nativeChainInclusion A).f q)

theorem nativeClosure : NativeClosure := by
  intro Y _ A
  refine ⟨?_,?_,?_,native_inclusion_boundary A⟩
  · intro m k f s hs
    exact (nativeSingular A).map f hs
  · intro m k s v hs
    exact native_affine_vertices A s _ v (affineSingular_apply s v) hs
  · exact native_prism_membership A
#print axioms smoothClosure
#print axioms nativeClosure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
