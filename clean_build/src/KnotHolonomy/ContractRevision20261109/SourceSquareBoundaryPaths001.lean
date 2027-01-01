import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeComplexEvaluation001
import KnotHolonomy.ContractRevision20261109.SourceIntegralPathBoundaries001

/-! The same four complex square edges underlying the original signed
cube product. Their original increasing clocks and signs are retained,
and an actual integral boundary identifies them with the traversed loop. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial BigOperators Topology
namespace KnotHolonomy.ContractRevision20261109.SourceSquareBoundaryPaths001
open DifferentialGeometry.Topology SourceContractiblePairBoundary
open SourceCubeFacetCombinatorics001 SourceIntegralPathBoundaries001
open KnotHolonomy.Topology.SingularLoopClass

abbrev PuncturedComplex := complexPuncturedPair.snd

def squareComplexVertex (v:Fin 2→Bool) : ℂ :=
  ⟨if v 0 then 1 else -1,if v 1 then 1 else -1⟩

theorem squareComplexVertex_ne_zero (v:Fin 2→Bool) : squareComplexVertex v≠0 := by
  intro h
  have hr:=congrArg Complex.re h
  cases hv:v 0 <;> simp [squareComplexVertex,hv] at hr

def squarePuncturedVertex (v:Fin 2→Bool) : PuncturedComplex :=
  ⟨squareComplexVertex v,squareComplexVertex_ne_zero v⟩

def squareComplexEdgeMap (i:Fin 4) : C(StdSimplex ℝ (Fin 2),ℂ) :=
  affineSimplexMap (squareComplexVertex ∘ squareEdgeBits i)

theorem squareComplexEdgeMap_ne_zero (i:Fin 4) (t:StdSimplex ℝ (Fin 2)) :
    squareComplexEdgeMap i t≠0 := by
  have hw:t.weights 0+t.weights 1=1 := by simpa [Fin.sum_univ_two] using t.total_of_fintype
  intro h
  have hr:=congrArg Complex.re h
  have hi:=congrArg Complex.im h
  fin_cases i
  all_goals try norm_num [squareComplexEdgeMap,affineSimplexMap,Fin.sum_univ_two,
    Function.comp_def,squareComplexVertex,squareEdgeBits,Complex.real_smul] at hr
  all_goals try norm_num [squareComplexEdgeMap,affineSimplexMap,Fin.sum_univ_two,
    Function.comp_def,squareComplexVertex,squareEdgeBits,Complex.real_smul] at hi
  all_goals linarith

def squarePuncturedEdgeMap (i:Fin 4) : C(StdSimplex ℝ (Fin 2),PuncturedComplex) where
  toFun t:=⟨squareComplexEdgeMap i t,squareComplexEdgeMap_ne_zero i t⟩
  continuous_toFun:=(squareComplexEdgeMap i).continuous.subtype_mk _

def squareEdgeSimplex (i:Fin 4) : integralSingularSimplex 1 PuncturedComplex :=
  (integralSingularSimplexEquiv 1 PuncturedComplex).symm (squarePuncturedEdgeMap i)

def squareEdgePath (i:Fin 4) :
    Path (squarePuncturedVertex (squareEdgeBits i 0)) (squarePuncturedVertex (squareEdgeBits i 1)) where
  toFun t:=squarePuncturedEdgeMap i (oneSimplexHomeomorph.symm t)
  continuous_toFun:=(squarePuncturedEdgeMap i).continuous.comp oneSimplexHomeomorph.symm.continuous
  source':=by
    have h:oneSimplexHomeomorph.symm 0=StdSimplex.single (0:Fin 2) := by
      apply oneSimplexHomeomorph.injective
      simp [oneSimplexHomeomorph]
    rw [h]
    apply Subtype.ext
    exact affineSimplexMap_vertex _ 0
  target':=by
    have h:oneSimplexHomeomorph.symm 1=StdSimplex.single (1:Fin 2) := by
      apply oneSimplexHomeomorph.injective
      simp [oneSimplexHomeomorph]
    rw [h]
    apply Subtype.ext
    exact affineSimplexMap_vertex _ 1

theorem squareEdgePath_simplex (i:Fin 4) : pathSimplex (squareEdgePath i)=squareEdgeSimplex i := by
  change singularSimplex ((squareEdgePath i).toContinuousMap.comp
    ⟨oneSimplexHomeomorph,oneSimplexHomeomorph.continuous⟩)=singularSimplex (squarePuncturedEdgeMap i)
  congr 1
  apply ContinuousMap.ext
  intro t
  change squarePuncturedEdgeMap i (oneSimplexHomeomorph.symm (oneSimplexHomeomorph t))=
    squarePuncturedEdgeMap i t
  rw [Homeomorph.symm_apply_apply]

def squareBoundaryChainI : (integralSingularChains PuncturedComplex).X 1 :=
  ∑ i:Fin 4,squareEdgeSign i • integralSimplexChain 1 (squareEdgeSimplex i)

theorem squareBoundaryChainI_literal : squareBoundaryChainI=
    pathChainI (squareEdgePath 0)+pathChainI (squareEdgePath 1)-
      pathChainI (squareEdgePath 2)-pathChainI (squareEdgePath 3) := by
  simp only [pathChainI,squareEdgePath_simplex,squareBoundaryChainI]
  norm_num [Fin.sum_univ_succ,squareEdgeSign]
  abel

def squareBoundaryLoop :
    Path (squarePuncturedVertex ![false,false]) (squarePuncturedVertex ![false,false]) :=
  ((squareEdgePath 0).trans (squareEdgePath 1)).trans
    ((squareEdgePath 2).symm.trans (squareEdgePath 3).symm)

def squareBoundaryLoopComparison : (integralSingularChains PuncturedComplex).X 2 :=
  fourEdgeConcatChainI (squareEdgePath 0) (squareEdgePath 1) (squareEdgePath 2).symm (squareEdgePath 3).symm-
    reversalChainI (squareEdgePath 2)-reversalChainI (squareEdgePath 3)

theorem squareBoundaryLoopComparison_boundary :
    (integralSingularChains PuncturedComplex).d 2 1 squareBoundaryLoopComparison=
      squareBoundaryChainI-pathChainI squareBoundaryLoop := by
  rw [squareBoundaryChainI_literal]
  exact signedSquareI_boundary (squareEdgePath 0) (squareEdgePath 1) (squareEdgePath 2) (squareEdgePath 3)

theorem squareBoundaryChainI_cycle :
    (integralSingularChains PuncturedComplex).d 1 0 squareBoundaryChainI=0 := by
  rw [squareBoundaryChainI_literal]
  simp only [map_sub,map_add,pathChainI_boundary]
  norm_num [squareEdgeBits]
  all_goals abel

#print axioms squareBoundaryLoopComparison_boundary
#print axioms squareBoundaryChainI_cycle
end KnotHolonomy.ContractRevision20261109.SourceSquareBoundaryPaths001
