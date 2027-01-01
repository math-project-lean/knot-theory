import KnotHolonomy.ContractRevision20261109.SourceCubeRaySingular001
import KnotHolonomy.ContractRevision20261109.SourceAmbientFourCover001

/-! Every original ray facet lies in its ACTUAL ray complement. The
literal common two-cycle is supported in their intersection by the
actual singular-basis intersection theorem and the supplied boundaries. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceCubeRaySupport001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open SourceCubeRaySingular001 SourceAmbientFourCover001

def positiveRaySet : Set E4 := {v | 0<v 0 ∨ orientedSpatialPart v≠0}
def negativeRaySet : Set E4 := {v | v 0<0 ∨ orientedSpatialPart v≠0}

theorem orientedSpatialPart_ne_of_coordinate {v:E4} (i:Fin 4) (hi:i≠0)
    (hv:v i≠0) : orientedSpatialPart v≠0 := by
  intro hz
  fin_cases i
  · exact hi rfl
  · exact hv (congrArg (fun w:EuclideanSpace ℝ (Fin 3)=>w 0) hz)
  · exact hv (congrArg (fun w:EuclideanSpace ℝ (Fin 3)=>w 1) hz)
  · have he:=congrArg (fun w:EuclideanSpace ℝ (Fin 3)=>w 2) hz
    exact hv (neg_eq_zero.mp he)

theorem positiveRaySet_subset_puncture : positiveRaySet⊆({0}ᶜ:Set E4) := by
  rintro v hv hz
  have hzero:v=0:=hz
  subst v
  rcases hv with h|h
  · exact lt_irrefl _ h
  · apply h
    ext i
    fin_cases i <;> simp [orientedSpatialPart]

theorem negativeRaySet_subset_puncture : negativeRaySet⊆({0}ᶜ:Set E4) := by
  rintro v hv hz
  have hzero:v=0:=hz
  subst v
  rcases hv with h|h
  · exact lt_irrefl _ h
  · apply h
    ext i
    fin_cases i <;> simp [orientedSpatialPart]

theorem originalPositiveRayFacets_mem :
    originalPositiveRayFacets∈integralSingularChainsIn 3 positiveRaySet := by
  classical
  unfold originalPositiveRayFacets
  apply Submodule.sum_mem
  intro π _
  apply (integralSingularChainsIn 3 positiveRaySet).toAddSubgroup.zsmul_mem
  apply Submodule.add_mem
  · apply Submodule.subset_span
    refine ⟨affineSingularSimplex 3 (cubeVertex 4 π ∘ (0:Fin 5).succAbove),?_,rfl⟩
    rintro _ ⟨t,rfl⟩
    change affineSimplexMap (cubeVertex 4 π ∘ (0:Fin 5).succAbove) t∈positiveRaySet
    by_cases h:π 0=0
    · left
      rw [←h,originalAmbientCubeFirstFace_coordinate]
      norm_num
    · right
      apply orientedSpatialPart_ne_of_coordinate (π 0) h
      rw [originalAmbientCubeFirstFace_coordinate]
      norm_num
  · split_ifs with h
    · apply Submodule.subset_span
      refine ⟨affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove),?_,rfl⟩
      rintro _ ⟨t,rfl⟩
      change affineSimplexMap (cubeVertex 4 π ∘ (4:Fin 5).succAbove) t∈positiveRaySet
      right
      apply orientedSpatialPart_ne_of_coordinate (π 3) h
      rw [originalAmbientCubeLastFace_coordinate]
      norm_num
    · exact Submodule.zero_mem _

theorem originalNegativeRayFacets_mem :
    originalNegativeRayFacets∈integralSingularChainsIn 3 negativeRaySet := by
  classical
  unfold originalNegativeRayFacets
  apply Submodule.sum_mem
  intro π _
  apply (integralSingularChainsIn 3 negativeRaySet).toAddSubgroup.zsmul_mem
  split_ifs with h
  · apply Submodule.subset_span
    refine ⟨affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove),?_,rfl⟩
    rintro _ ⟨t,rfl⟩
    change affineSimplexMap (cubeVertex 4 π ∘ (4:Fin 5).succAbove) t∈negativeRaySet
    left
    rw [←h,originalAmbientCubeLastFace_coordinate]
    norm_num
  · exact Submodule.zero_mem _

theorem originalSpatialBoundary_ray_mem :
    originalSpatialBoundary∈integralSingularChainsIn 2 (positiveRaySet∩negativeRaySet) := by
  rw [integralSingularChainsIn_inter]
  constructor
  · have h:=integralSingularChainsIn_boundary 2 positiveRaySet originalPositiveRayFacets_mem
    rwa [originalPositiveRayFacets_boundary] at h
  · have h:=integralSingularChainsIn_boundary 2 negativeRaySet originalNegativeRayFacets_mem
    rw [originalNegativeRayFacets_boundary] at h
    exact (Submodule.neg_mem_iff _).mp h

#print axioms originalPositiveRayFacets_mem
#print axioms originalNegativeRayFacets_mem
#print axioms originalSpatialBoundary_ray_mem
end KnotHolonomy.ContractRevision20261109.SourceCubeRaySupport001
