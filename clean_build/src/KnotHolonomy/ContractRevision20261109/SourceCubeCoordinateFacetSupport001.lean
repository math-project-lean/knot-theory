import KnotHolonomy.ContractRevision20261109.SourceCubeFacetSingular001

/-! The original cube boundary splits into its actual two coordinate
open pieces. Every retained facet lies in its stated piece because the
unchanged original coordinate is exactly +1 or -1. No smallness, support
certificate or Mayer boundary value is a new input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceCubeCoordinateFacetSupport001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open SourceCubeFacetSingular001

def coordinateNonzeroSet (P:Fin 4→Prop) : Set E4 := {v | ∃ i,P i ∧ v i≠0}

def coordinateFacetGroup (P:Fin 4→Prop) : Chain 3 E4 := by
  classical
  exact ∑ π:Equiv.Perm (Fin 4),((Equiv.Perm.sign π:ℤˣ):ℤ) •
    ((if P (π 0) then integralSimplexChain 3
      (affineSingularSimplex 3 (cubeVertex 4 π ∘ (0:Fin 5).succAbove)) else 0)+
     (if P (π 3) then integralSimplexChain 3
      (affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove)) else 0))

theorem coordinateFacetGroup_supported (P:Fin 4→Prop) :
    SupportedIn 3 (coordinateNonzeroSet P) (coordinateFacetGroup P) := by
  classical
  rw [SupportedIn,←integralSingularChainsIn_eq_range]
  unfold coordinateFacetGroup
  apply Submodule.sum_mem
  intro π _
  apply (integralSingularChainsIn 3 (coordinateNonzeroSet P)).toAddSubgroup.zsmul_mem
  apply Submodule.add_mem
  · split_ifs with h
    · apply Submodule.subset_span
      refine ⟨affineSingularSimplex 3 (cubeVertex 4 π ∘ (0:Fin 5).succAbove),?_,rfl⟩
      rintro _ ⟨t,rfl⟩
      refine ⟨π 0,h,?_⟩
      change integralSingularSimplexEquiv 3 E4
        (affineSingularSimplex 3 (cubeVertex 4 π ∘ (0:Fin 5).succAbove)) t (π 0)≠0
      simp only [affineSingularSimplex,Equiv.apply_symm_apply]
      rw [originalAmbientCubeFirstFace_coordinate]
      norm_num
    · exact Submodule.zero_mem _
  · split_ifs with h
    · apply Submodule.subset_span
      refine ⟨affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove),?_,rfl⟩
      rintro _ ⟨t,rfl⟩
      refine ⟨π 3,h,?_⟩
      change integralSingularSimplexEquiv 3 E4
        (affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove)) t (π 3)≠0
      simp only [affineSingularSimplex,Equiv.apply_symm_apply]
      rw [originalAmbientCubeLastFace_coordinate]
      norm_num
    · exact Submodule.zero_mem _

theorem originalCube_boundary_coordinate_split (P:Fin 4→Prop) :
    (integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex)=
      coordinateFacetGroup P+coordinateFacetGroup (fun i=>¬P i) := by
  classical
  rw [originalAmbientCubeChain_boundary]
  unfold originalAmbientCubeFaceSum coordinateFacetGroup
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h0:P (π 0) <;> by_cases h3:P (π 3) <;>
    simp [h0,h3,zsmul_add,zsmul_zero,add_comm]

theorem firstCoordinateFacetGroup_original :
    coordinateFacetGroup (fun i=>i.val<2)=originalCubeFirstFacetGroup := by
  classical
  unfold coordinateFacetGroup originalCubeFirstFacetGroup
  apply Finset.sum_congr rfl
  intro π _
  by_cases h0:(π 0).val<2 <;> by_cases h3:(π 3).val<2 <;> simp [h0,h3]

def originalCubeSecondFacetGroup : Chain 3 E4 :=
  coordinateFacetGroup (fun i=>¬i.val<2)

theorem originalCube_boundary_first_second :
    (integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex)=
      originalCubeFirstFacetGroup+originalCubeSecondFacetGroup := by
  simpa only [firstCoordinateFacetGroup_original,originalCubeSecondFacetGroup] using
    originalCube_boundary_coordinate_split (fun i=>i.val<2)

theorem originalCubeFirstFacetGroup_supported :
    SupportedIn 3 (coordinateNonzeroSet (fun i=>i.val<2)) originalCubeFirstFacetGroup := by
  rw [←firstCoordinateFacetGroup_original]
  exact coordinateFacetGroup_supported _

theorem originalCubeSecondFacetGroup_supported :
    SupportedIn 3 (coordinateNonzeroSet (fun i=>¬i.val<2)) originalCubeSecondFacetGroup :=
  coordinateFacetGroup_supported _

#print axioms originalCube_boundary_first_second
#print axioms originalCubeFirstFacetGroup_supported
#print axioms originalCubeSecondFacetGroup_supported
end KnotHolonomy.ContractRevision20261109.SourceCubeCoordinateFacetSupport001
