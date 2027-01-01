import KnotHolonomy.ContractRevision20261109.SourceSquareBoundaryPaths001
import KnotHolonomy.ContractRevision20261109.SourceSingularProductNaturality001

/-! The actual signed 32 triangles of the original cube overlap are the
literal shuffle product of the same two complex square boundaries. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial BigOperators Topology
namespace KnotHolonomy.ContractRevision20261109.SourceComplexSquareProduct001
open KnotHolonomy.Dots.SharedGeometry DifferentialGeometry.Topology
open SourceOriginalCubeFourClass001 SourceCubeFacetCombinatorics001 SourceCubeFacetSingular001
open SourceSquareBoundaryPaths001 SourceSingularProductPrism001 SourceIntegralSingularProduct001

def squareProductEmbedding : C(PuncturedComplex×PuncturedComplex,E4) where
  toFun q:=complexStandardCoordinates (q.1.val,q.2.val)
  continuous_toFun:=complexStandardCoordinates.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

theorem complexStandardCoordinates_affine3 (v w:Fin 3→ℂ) (t:StdSimplex ℝ (Fin 3)) :
    complexStandardCoordinates (affineSimplexMap v t,affineSimplexMap w t)=
      affineSimplexMap (fun i=>complexStandardCoordinates (v i,w i)) t := by
  ext i
  fin_cases i <;>
    simp [complexStandardCoordinates,affineSimplexMap,Fin.sum_univ_three,Complex.real_smul]

theorem complexStandardCoordinates_squareVertex (v w:Fin 2→Bool) :
    complexStandardCoordinates (squareComplexVertex v,squareComplexVertex w)=
      cubeBitsRealVertex (pairSquareVertex v w) := by
  ext i
  fin_cases i <;> rfl

theorem squareProductSimplex_embedding (i j:Fin 4) (a b:Fin 3→Fin 2) :
    integralSingularSimplexMap 2 squareProductEmbedding
      (productSimplex (squareEdgeSimplex i) (squareEdgeSimplex j) a b)=
      affineSingularSimplex 2 (fun k=>complexStandardCoordinates
        (squareComplexVertex (squareEdgeBits i (a k)),squareComplexVertex (squareEdgeBits j (b k)))) := by
  apply (integralSingularSimplexEquiv 2 E4).injective
  apply ContinuousMap.ext
  intro t
  rw [integralSingularSimplexMap_apply]
  change complexStandardCoordinates
    (affineSimplexMap (squareComplexVertex ∘ squareEdgeBits i) (StdSimplex.map a t),
     affineSimplexMap (squareComplexVertex ∘ squareEdgeBits j) (StdSimplex.map b t))=
    affineSimplexMap (fun k=>complexStandardCoordinates
      (squareComplexVertex (squareEdgeBits i (a k)),squareComplexVertex (squareEdgeBits j (b k)))) t
  rw [affineSimplexMap_map,affineSimplexMap_map]
  exact complexStandardCoordinates_affine3 _ _ t

theorem squareProductSimplex_B (i j:Fin 4) :
    integralSingularSimplexMap 2 squareProductEmbedding
      (productSimplex (squareEdgeSimplex i) (squareEdgeSimplex j) ![0,1,1] ![0,0,1])=
      affineSingularSimplex 2 (cubeBitsRealVertex ∘ squareProductTriangleB i j) := by
  rw [squareProductSimplex_embedding]
  congr 1
  funext k
  fin_cases k <;> exact complexStandardCoordinates_squareVertex _ _

theorem squareProductSimplex_A (i j:Fin 4) :
    integralSingularSimplexMap 2 squareProductEmbedding
      (productSimplex (squareEdgeSimplex i) (squareEdgeSimplex j) ![0,0,1] ![0,1,1])=
      affineSingularSimplex 2 (cubeBitsRealVertex ∘ squareProductTriangleA i j) := by
  rw [squareProductSimplex_embedding]
  congr 1
  funext k
  fin_cases k <;> exact complexStandardCoordinates_squareVertex _ _

theorem product11_square_embedding (i j:Fin 4) :
    (integralSingularChainMap squareProductEmbedding).f 2
      (product11 (squareEdgeSimplex i) (squareEdgeSimplex j))=
      integralSimplexChain 2 (affineSingularSimplex 2 (cubeBitsRealVertex ∘ squareProductTriangleB i j))-
      integralSimplexChain 2 (affineSingularSimplex 2 (cubeBitsRealVertex ∘ squareProductTriangleA i j)) := by
  simp only [product11,map_sub,integralSimplexChain_map,squareProductSimplex_B,squareProductSimplex_A]

theorem squareBoundaryProduct_embedding :
    (integralSingularChainMap squareProductEmbedding).f 2
      (chainProduct11 squareBoundaryChainI squareBoundaryChainI)=originalSquareProductChain := by
  rw [squareBoundaryChainI_literal]
  simp only [SourceIntegralPathBoundaries001.pathChainI,squareEdgePath_simplex,
    map_add,map_sub,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    chainProduct11,extendProduct_simplex]
  simp only [map_add,map_sub,product11_square_embedding]
  norm_num [originalSquareProductChain,Fin.sum_univ_succ,squareEdgeSign]
  all_goals abel

#print axioms squareBoundaryProduct_embedding
end KnotHolonomy.ContractRevision20261109.SourceComplexSquareProduct001
