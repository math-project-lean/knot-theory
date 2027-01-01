import KnotHolonomy.ContractRevision20261109.SourceOriginalSpatialSphereChains001
import KnotHolonomy.ContractRevision20261109.SourceSquarePositiveClockBoundary001

/-! The literal final square boundary is the same old complex square
under its actual affine embedding (-1,-1,Re z,Im z). No homology class
or winding input is used in this comparison. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Convexity
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalPlaneSquareEmbedding001
open KnotHolonomy.Dots.SharedGeometry DifferentialGeometry.Topology
open SourceCubeFacetCombinatorics001 SourceCubeFacetSingular001 SourceCubeRayCombinatorics001
open SourceCubeRaySingular001 SourceSpatialHemisphereSupport001 SourceIntegralCarrierBoundary001
open SourceOriginalSpatialSphereChains001 SourceSquareBoundaryPaths001 SourceOriginalSquareProductRadial001

def planeVector (z:ℂ) : E4 := WithLp.toLp 2 ![-1,-1,z.re,z.im]
theorem planeVector_continuous : Continuous planeVector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [planeVector] <;> fun_prop

theorem planeVector_both (z:PuncturedComplex) : planeVector z.val∈normalNorthSet∩normalSouthSet := by
  have h:z.val.re≠0 ∨ z.val.im≠0 := by
    by_contra he
    push Not at he
    apply z.property
    exact Complex.ext he.1 he.2
  exact ⟨Or.inr h,Or.inr h⟩

def planeSquareEmbedding : C(PuncturedComplex,↥(normalNorthSet∩normalSouthSet)) where
  toFun z:=⟨planeVector z.val,planeVector_both z⟩
  continuous_toFun:=(planeVector_continuous.comp continuous_subtype_val).subtype_mk _

def planeSquareAmbientEmbedding : C(PuncturedComplex,E4) :=
  (singularSubspaceInclusion (normalNorthSet∩normalSouthSet)).comp planeSquareEmbedding

theorem planeVector_affine2 (v:Fin 2→ℂ) (t:StdSimplex ℝ (Fin 2)) :
    planeVector (affineSimplexMap v t)=affineSimplexMap (planeVector ∘ v) t := by
  have hw:t.weights 0+t.weights 1=1 := by
    simpa [Fin.sum_univ_two] using t.total_of_fintype
  ext i
  fin_cases i <;>
    simp [planeVector,affineSimplexMap,Fin.sum_univ_two,Function.comp_def,Complex.real_smul]
  all_goals linarith

theorem planeVector_squareVertex (i:Fin 4) (k:Fin 2) :
    planeVector (squareComplexVertex (squareEdgeBits i k))=
      cubeBitsRealVertex (planeSquareEdgeBits i k) := by
  ext j
  fin_cases j <;> rfl

theorem squareEdge_plane_embedding (i:Fin 4) :
    integralSingularSimplexMap 1 planeSquareAmbientEmbedding (squareEdgeSimplex i)=
      affineSingularSimplex 1 (cubeBitsRealVertex ∘ planeSquareEdgeBits i) := by
  apply (integralSingularSimplexEquiv 1 E4).injective
  apply ContinuousMap.ext
  intro t
  rw [integralSingularSimplexMap_apply]
  change planeVector (affineSimplexMap (squareComplexVertex ∘ squareEdgeBits i) t)=
    affineSimplexMap (cubeBitsRealVertex ∘ planeSquareEdgeBits i) t
  rw [planeVector_affine2]
  have hv:planeVector ∘ squareComplexVertex ∘ squareEdgeBits i=
      cubeBitsRealVertex ∘ planeSquareEdgeBits i := by
    funext k
    exact planeVector_squareVertex i k
  rw [hv]

theorem squareBoundary_plane_embedding :
    (integralSingularChainMap planeSquareAmbientEmbedding).f 1 squareBoundaryChainI=
      originalPlaneSquareBoundary := by
  simp only [squareBoundaryChainI,map_sum,map_zsmul,integralSimplexChain_map,
    squareEdge_plane_embedding,originalPlaneSquareBoundary,planeSquareBoundaryBits,
    cubeBitsEvaluation_single]

theorem normalBothCarrier_original_square :
    (integralSingularChainMap planeSquareEmbedding).f 1 squareBoundaryChainI=normalBothCarrier := by
  apply integralSingularChainInclusion_injective 1 (normalNorthSet∩normalSouthSet)
  rw [normalBothCarrier,carrierChain_inclusion,integralChainMap_comp_apply]
  exact squareBoundary_plane_embedding

def planeSquareSphereEquator : C(PuncturedComplex,SourceSphereHemisphereCover001.sphereEquatorOpen) :=
  normalBothToSphere.comp planeSquareEmbedding

theorem sphereCubeEquator_original_square :
    sphereCubeEquatorChainI=
      (integralSingularChainMap planeSquareSphereEquator).f 1 squareBoundaryChainI := by
  rw [sphereCubeEquatorChainI,←normalBothCarrier_original_square,integralChainMap_comp_apply]
  rfl

#print axioms normalBothCarrier_original_square
#print axioms sphereCubeEquator_original_square
end KnotHolonomy.ContractRevision20261109.SourceOriginalPlaneSquareEmbedding001
