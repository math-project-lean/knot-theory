import KnotHolonomy.ContractRevision20261109.SourceCubeRayCombinatorics001
import KnotHolonomy.ContractRevision20261109.SourceOriginalCubePunctureChains001

/-! The exact ray-facet identities on the ORIGINAL integral singular
chains. The two successive connecting cycles are literal boundaries of
the ordered three-cube and square. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceCubeRaySingular001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open SourceCubeFacetCombinatorics001 SourceCubeFacetSingular001 SourceCubeRayCombinatorics001

def originalPositiveRayFacets : Chain 3 E4 :=
  ∑ π:Equiv.Perm (Fin 4),((Equiv.Perm.sign π:ℤˣ):ℤ) •
    (integralSimplexChain 3
      (affineSingularSimplex 3 (cubeVertex 4 π ∘ (0:Fin 5).succAbove))+
      (if π 3≠0 then integralSimplexChain 3
        (affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove)) else 0))
def originalNegativeRayFacets : Chain 3 E4 :=
  ∑ π:Equiv.Perm (Fin 4),((Equiv.Perm.sign π:ℤˣ):ℤ) •
    (if π 3=0 then integralSimplexChain 3
      (affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove)) else 0)

theorem originalCube_boundary_ray_split :
    (integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex)=
      originalPositiveRayFacets+originalNegativeRayFacets := by
  classical
  rw [originalAmbientCubeChain_boundary]
  unfold originalAmbientCubeFaceSum originalPositiveRayFacets originalNegativeRayFacets
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h:π 3=0 <;> simp [h,zsmul_add,zsmul_zero]

def originalSpatialCube : Chain 3 E4 := cubeBitsEvaluation 3 spatialCubeBits
def originalSpatialBoundary : Chain 2 E4 := cubeBitsEvaluation 2 (cubeBoundaryBits spatialCubeBits)
def originalSpatialNorthFaces : Chain 2 E4 := cubeBitsEvaluation 2 spatialNorthFaceBits
def originalSpatialSouthFaces : Chain 2 E4 := cubeBitsEvaluation 2 spatialSouthFaceBits
def originalPlaneSquare : Chain 2 E4 := cubeBitsEvaluation 2 planeSquareBits
def originalPlaneSquareBoundary : Chain 1 E4 := cubeBitsEvaluation 1 planeSquareBoundaryBits

theorem cubeBitsEvaluation_negative_ray :
    cubeBitsEvaluation 3 negativeFirstCubeFacetBits=originalNegativeRayFacets := by
  classical
  simp only [negativeFirstCubeFacetBits,originalNegativeRayFacets,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h:π 3=0 <;>
    simp [h,map_zero,cubeBitsEvaluation_single,←Function.comp_assoc,cubeBitsRealVertex_original]

theorem originalNegativeRayFacets_spatial : originalNegativeRayFacets= -originalSpatialCube := by
  rw [←cubeBitsEvaluation_negative_ray,negativeFirstCubeFacetBits_spatial,map_neg]
  rfl

theorem originalSpatialCube_boundary :
    (integralSingularChains E4).d 3 2 originalSpatialCube=originalSpatialBoundary :=
  cubeBitsEvaluation_boundary _

theorem originalSpatialBoundary_split :
    originalSpatialBoundary=originalSpatialNorthFaces+originalSpatialSouthFaces := by
  rw [originalSpatialBoundary,spatialCubeBits_boundary,map_add]
  rfl

theorem originalSpatialSouthFaces_square : originalSpatialSouthFaces= -originalPlaneSquare := by
  rw [originalSpatialSouthFaces,spatialSouthFaceBits_square,map_neg]
  rfl

theorem originalNegativeRayFacets_boundary :
    (integralSingularChains E4).d 3 2 originalNegativeRayFacets= -originalSpatialBoundary := by
  rw [originalNegativeRayFacets_spatial,map_neg,originalSpatialCube_boundary]

theorem originalPositiveRayFacets_boundary :
    (integralSingularChains E4).d 3 2 originalPositiveRayFacets=originalSpatialBoundary := by
  have hz : (integralSingularChains E4).d 3 2
      ((integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex))=0 := by
    change ((integralSingularChains E4).d 4 3 ≫ (integralSingularChains E4).d 3 2) _=0
    rw [HomologicalComplex.d_comp_d]
    rfl
  rw [originalCube_boundary_ray_split,map_add,originalNegativeRayFacets_boundary] at hz
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hz)

theorem originalSpatialBoundary_cycle :
    (integralSingularChains E4).d 2 1 originalSpatialBoundary=0 := by
  rw [←originalSpatialCube_boundary]
  change ((integralSingularChains E4).d 3 2 ≫ (integralSingularChains E4).d 2 1) _=0
  rw [HomologicalComplex.d_comp_d]
  rfl

theorem cubeBitsEvaluation_boundary_two (c:CubeChainBits 2) :
    (integralSingularChains E4).d 2 1 (cubeBitsEvaluation 2 c)=
      cubeBitsEvaluation 1 (boundaryTwoBits c) := by
  have he : ((integralSingularChains E4).d 2 1).hom.comp (cubeBitsEvaluation 2)=
      (cubeBitsEvaluation 1).comp boundaryTwoBits := by
    apply Finsupp.lhom_ext
    intro s a
    simp only [LinearMap.comp_apply,cubeBitsEvaluation,boundaryTwoBits,
      Finsupp.linearCombination_single,Int.cast_smul_eq_zsmul,map_zsmul,map_sum,
      integralSimplexChain_boundary,affineSingularSimplex_face,triangleBoundaryBits,
      one_smul,Function.comp_def]
    have hsm := Int.cast_smul_eq_zsmul ℤ a
      (integralSimplexChain 2 (affineSingularSimplex 2 (fun x=>cubeBitsRealVertex (s x))))
    simp only [Int.cast_id] at hsm
    rw [hsm,map_zsmul,integralSimplexChain_boundary]
    simp only [affineSingularSimplex_face,Function.comp_def]
  exact congrArg (fun f:CubeChainBits 2 →ₗ[ℤ] Chain 1 E4=>f c) he

theorem originalPlaneSquare_boundary :
    (integralSingularChains E4).d 2 1 originalPlaneSquare=originalPlaneSquareBoundary := by
  rw [originalPlaneSquare,cubeBitsEvaluation_boundary_two,planeSquareBits_boundary]
  rfl

theorem originalSpatialSouthFaces_boundary :
    (integralSingularChains E4).d 2 1 originalSpatialSouthFaces= -originalPlaneSquareBoundary := by
  rw [originalSpatialSouthFaces_square,map_neg,originalPlaneSquare_boundary]

theorem originalSpatialNorthFaces_boundary :
    (integralSingularChains E4).d 2 1 originalSpatialNorthFaces=originalPlaneSquareBoundary := by
  have hz:=originalSpatialBoundary_cycle
  rw [originalSpatialBoundary_split,map_add,originalSpatialSouthFaces_boundary] at hz
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hz)

theorem originalPlaneSquareBoundary_cycle :
    (integralSingularChains E4).d 1 0 originalPlaneSquareBoundary=0 := by
  rw [←originalPlaneSquare_boundary]
  change ((integralSingularChains E4).d 2 1 ≫ (integralSingularChains E4).d 1 0) _=0
  rw [HomologicalComplex.d_comp_d]
  rfl

#print axioms originalPositiveRayFacets_boundary
#print axioms originalSpatialNorthFaces_boundary
#print axioms originalPlaneSquareBoundary_cycle
end KnotHolonomy.ContractRevision20261109.SourceCubeRaySingular001
