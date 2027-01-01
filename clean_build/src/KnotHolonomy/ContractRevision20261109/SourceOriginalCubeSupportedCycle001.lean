import KnotHolonomy.ContractRevision20261109.SourceCubeCoordinateFacetSupport001

/-! The unchanged square-product chain is an actual cycle supported in the
actual overlap. Its support follows from the two genuine facet chains and
uniqueness of the original singular basis; no support or cycle premise is added. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeSupportedCycle001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open SourceCubeFacetSingular001 SourceCubeCoordinateFacetSupport001

abbrev originalCoordinateU : Set E4 := coordinateNonzeroSet (fun i=>i.val<2)
abbrev originalCoordinateV : Set E4 := coordinateNonzeroSet (fun i=>¬i.val<2)

theorem originalCubeSecondFacetGroup_boundary :
    (integralSingularChains E4).d 3 2 originalCubeSecondFacetGroup=
      originalSquareProductChain := by
  have hz : (integralSingularChains E4).d 3 2
      ((integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex))=0 := by
    change ((integralSingularChains E4).d 4 3 ≫
      (integralSingularChains E4).d 3 2) _=0
    rw [HomologicalComplex.d_comp_d]
    rfl
  rw [originalCube_boundary_first_second,map_add,originalCubeFirstFacetGroup_boundary] at hz
  exact (neg_add_eq_zero.mp hz).symm

theorem originalSquareProductChain_cycle :
    (integralSingularChains E4).d 2 1 originalSquareProductChain=0 := by
  rw [←originalCubeSecondFacetGroup_boundary]
  change ((integralSingularChains E4).d 3 2 ≫
    (integralSingularChains E4).d 2 1) _=0
  rw [HomologicalComplex.d_comp_d]
  rfl

theorem originalSquareProductChain_supported :
    SupportedIn 2 (originalCoordinateU∩originalCoordinateV) originalSquareProductChain := by
  rw [SupportedIn,←integralSingularChainsIn_eq_range,integralSingularChainsIn_inter]
  constructor
  · have h:=originalCubeFirstFacetGroup_supported
    rw [SupportedIn,←integralSingularChainsIn_eq_range] at h
    have hb:=integralSingularChainsIn_boundary 2 originalCoordinateU h
    rw [originalCubeFirstFacetGroup_boundary] at hb
    exact (Submodule.neg_mem_iff _).mp hb
  · have h:=originalCubeSecondFacetGroup_supported
    rw [SupportedIn,←integralSingularChainsIn_eq_range] at h
    have hb:=integralSingularChainsIn_boundary 2 originalCoordinateV h
    rwa [originalCubeSecondFacetGroup_boundary] at hb

theorem originalCoordinateU_subset_puncture : originalCoordinateU⊆({0}ᶜ:Set E4) := by
  rintro v ⟨i,hi,hv⟩
  change v≠0
  intro h
  apply hv
  rw [h]
  rfl

theorem originalCoordinateV_subset_puncture : originalCoordinateV⊆({0}ᶜ:Set E4) := by
  rintro v ⟨i,hi,hv⟩
  change v≠0
  intro h
  apply hv
  rw [h]
  rfl

#print axioms originalCubeSecondFacetGroup_boundary
#print axioms originalSquareProductChain_cycle
#print axioms originalSquareProductChain_supported
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeSupportedCycle001
