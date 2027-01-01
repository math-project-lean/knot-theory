import KnotHolonomy.ContractRevision20261109.SourceIntegralCarrierBoundary001

/-! Actual original cube chains on the actual puncture and its two original
coordinate pieces. Every carrier, cycle and boundary equation is supplied
from the same signed24 cube; no generator or small-cycle premise is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubePunctureChains001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open SourceCubeFacetSingular001 SourceCubeCoordinateFacetSupport001
open SourceOriginalCubeSupportedCycle001 SourceIntegralCarrierBoundary001

abbrev originalPunctureSet : Set E4 := {0}ᶜ
abbrev OriginalPuncture := ↥originalPunctureSet
abbrev originalPuncturedU : Set OriginalPuncture :=
  subspaceIntersection originalCoordinateU originalPunctureSet
abbrev originalPuncturedV : Set OriginalPuncture :=
  subspaceIntersection originalCoordinateV originalPunctureSet

theorem coordinateNonzeroSet_isOpen (P:Fin 4→Prop) : IsOpen (coordinateNonzeroSet P) := by
  have h : coordinateNonzeroSet P=⋃i,⋃(_h:P i),{v:E4 | v i≠0} := by
    ext v
    simp [coordinateNonzeroSet]
  rw [h]
  exact isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>(isOpen_ne : IsOpen {x:ℝ | x≠0}).preimage (by fun_prop)))

theorem originalPuncturedU_isOpen : IsOpen originalPuncturedU :=
  (coordinateNonzeroSet_isOpen _).preimage continuous_subtype_val

theorem originalPuncturedV_isOpen : IsOpen originalPuncturedV :=
  (coordinateNonzeroSet_isOpen _).preimage continuous_subtype_val

theorem originalPuncturedUV_cover : originalPuncturedU∪originalPuncturedV=univ := by
  apply Set.eq_univ_of_forall
  intro v
  have hv : ∃i:Fin 4,v.val i≠0 := by
    by_contra h
    push Not at h
    apply v.property
    ext i
    exact h i
  rcases hv with ⟨i,hi⟩
  by_cases h:i.val<2
  · exact Or.inl ⟨i,h,hi⟩
  · exact Or.inr ⟨i,h,hi⟩

theorem firstFacet_mem : originalCubeFirstFacetGroup∈integralSingularChainsIn 3 originalCoordinateU := by
  have h:=originalCubeFirstFacetGroup_supported
  rwa [SupportedIn,←integralSingularChainsIn_eq_range] at h

theorem secondFacet_mem : originalCubeSecondFacetGroup∈integralSingularChainsIn 3 originalCoordinateV := by
  have h:=originalCubeSecondFacetGroup_supported
  rwa [SupportedIn,←integralSingularChainsIn_eq_range] at h

theorem squareProduct_mem : originalSquareProductChain∈
    integralSingularChainsIn 2 (originalCoordinateU∩originalCoordinateV) := by
  have h:=originalSquareProductChain_supported
  rwa [SupportedIn,←integralSingularChainsIn_eq_range] at h

theorem firstFacet_puncture_mem : originalCubeFirstFacetGroup∈
    integralSingularChainsIn 3 originalPunctureSet :=
  integralSingularChainsIn_mono 3 originalCoordinateU_subset_puncture firstFacet_mem

theorem secondFacet_puncture_mem : originalCubeSecondFacetGroup∈
    integralSingularChainsIn 3 originalPunctureSet :=
  integralSingularChainsIn_mono 3 originalCoordinateV_subset_puncture secondFacet_mem

theorem squareProduct_puncture_mem : originalSquareProductChain∈
    integralSingularChainsIn 2 originalPunctureSet :=
  integralSingularChainsIn_mono 2
    (inter_subset_left.trans originalCoordinateU_subset_puncture) squareProduct_mem

def originalFirstPunctureChain : (integralSingularChains OriginalPuncture).X 3 :=
  carrierChain 3 originalPunctureSet originalCubeFirstFacetGroup firstFacet_puncture_mem

def originalSecondPunctureChain : (integralSingularChains OriginalPuncture).X 3 :=
  carrierChain 3 originalPunctureSet originalCubeSecondFacetGroup secondFacet_puncture_mem

def originalProductPunctureChain : (integralSingularChains OriginalPuncture).X 2 :=
  carrierChain 2 originalPunctureSet originalSquareProductChain squareProduct_puncture_mem

theorem originalFirstPunctureChain_boundary :
    (integralSingularChains OriginalPuncture).d 3 2 originalFirstPunctureChain=
      -originalProductPunctureChain := by
  unfold originalFirstPunctureChain originalProductPunctureChain
  rw [carrierChain_boundary 2 originalPunctureSet originalCubeFirstFacetGroup
    (-originalSquareProductChain) firstFacet_puncture_mem
    ((integralSingularChainsIn 2 originalPunctureSet).neg_mem squareProduct_puncture_mem)
    originalCubeFirstFacetGroup_boundary,carrierChain_neg]

theorem originalSecondPunctureChain_boundary :
    (integralSingularChains OriginalPuncture).d 3 2 originalSecondPunctureChain=
      originalProductPunctureChain :=
  carrierChain_boundary 2 originalPunctureSet _ _ secondFacet_puncture_mem
    squareProduct_puncture_mem originalCubeSecondFacetGroup_boundary

theorem originalProductPunctureChain_cycle :
    (integralSingularChains OriginalPuncture).d 2 1 originalProductPunctureChain=0 := by
  unfold originalProductPunctureChain
  rw [carrierChain_boundary 1 originalPunctureSet originalSquareProductChain 0
    squareProduct_puncture_mem ((integralSingularChainsIn 1 originalPunctureSet).zero_mem)
    originalSquareProductChain_cycle,carrierChain_zero]

theorem originalFirstPunctureChain_mem : originalFirstPunctureChain∈
    integralSingularChainsIn 3 originalPuncturedU :=
  carrierChain_subspace_support 3 originalCoordinateU originalPunctureSet
    originalCubeFirstFacetGroup firstFacet_mem firstFacet_puncture_mem

theorem originalSecondPunctureChain_mem : originalSecondPunctureChain∈
    integralSingularChainsIn 3 originalPuncturedV :=
  carrierChain_subspace_support 3 originalCoordinateV originalPunctureSet
    originalCubeSecondFacetGroup secondFacet_mem secondFacet_puncture_mem

theorem originalProductPunctureChain_mem : originalProductPunctureChain∈
    integralSingularChainsIn 2 (originalPuncturedU∩originalPuncturedV) :=
  carrierChain_subspace_support 2 (originalCoordinateU∩originalCoordinateV) originalPunctureSet
    originalSquareProductChain squareProduct_mem squareProduct_puncture_mem

def originalCubeUChain : (integralSingularChains originalPuncturedU).X 3 :=
  carrierChain 3 originalPuncturedU originalFirstPunctureChain originalFirstPunctureChain_mem

def originalCubeVChain : (integralSingularChains originalPuncturedV).X 3 :=
  carrierChain 3 originalPuncturedV originalSecondPunctureChain originalSecondPunctureChain_mem

def originalCubeUVChain : (integralSingularChains ↥(originalPuncturedU∩originalPuncturedV)).X 2 :=
  carrierChain 2 (originalPuncturedU∩originalPuncturedV)
    originalProductPunctureChain originalProductPunctureChain_mem

theorem originalCubeUVChain_cycle :
    (integralSingularChains ↥(originalPuncturedU∩originalPuncturedV)).d 2 1 originalCubeUVChain=0 := by
  unfold originalCubeUVChain
  rw [carrierChain_boundary 1 (originalPuncturedU∩originalPuncturedV) originalProductPunctureChain 0
    originalProductPunctureChain_mem ((integralSingularChainsIn 1 _).zero_mem)
    originalProductPunctureChain_cycle,carrierChain_zero]

theorem originalCubeUChain_boundary :
    (integralSingularChains originalPuncturedU).d 3 2 originalCubeUChain=
      -(integralSingularChainMap (ContinuousMap.inclusion
        (inter_subset_left : originalPuncturedU∩originalPuncturedV⊆originalPuncturedU))).f 2
          originalCubeUVChain := by
  have hp:=integralSingularChainsIn_mono 2
    (inter_subset_left : originalPuncturedU∩originalPuncturedV⊆originalPuncturedU)
    originalProductPunctureChain_mem
  unfold originalCubeUChain originalCubeUVChain
  rw [carrierChain_boundary 2 originalPuncturedU originalFirstPunctureChain
    (-originalProductPunctureChain) originalFirstPunctureChain_mem
    ((integralSingularChainsIn 2 originalPuncturedU).neg_mem hp)
    originalFirstPunctureChain_boundary,carrierChain_neg,
    carrierChain_subset 2 inter_subset_left _ originalProductPunctureChain_mem hp]

theorem originalCubeVChain_boundary :
    (integralSingularChains originalPuncturedV).d 3 2 originalCubeVChain=
      (integralSingularChainMap (ContinuousMap.inclusion
        (inter_subset_right : originalPuncturedU∩originalPuncturedV⊆originalPuncturedV))).f 2
          originalCubeUVChain := by
  have hp:=integralSingularChainsIn_mono 2
    (inter_subset_right : originalPuncturedU∩originalPuncturedV⊆originalPuncturedV)
    originalProductPunctureChain_mem
  unfold originalCubeVChain originalCubeUVChain
  rw [carrierChain_boundary 2 originalPuncturedV originalSecondPunctureChain
    originalProductPunctureChain originalSecondPunctureChain_mem hp
    originalSecondPunctureChain_boundary,
    carrierChain_subset 2 inter_subset_right _ originalProductPunctureChain_mem hp]

def originalCubePunctureBoundary : (integralSingularChains OriginalPuncture).X 3 :=
  originalFirstPunctureChain+originalSecondPunctureChain

theorem originalCubePunctureBoundary_cycle :
    (integralSingularChains OriginalPuncture).d 3 2 originalCubePunctureBoundary=0 := by
  rw [originalCubePunctureBoundary,map_add,originalFirstPunctureChain_boundary,
    originalSecondPunctureChain_boundary,neg_add_cancel]

theorem originalCubePunctureBoundary_inclusion :
    (integralSingularChainMap (singularSubspaceInclusion originalPunctureSet)).f 3
      originalCubePunctureBoundary=
        (integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex) := by
  rw [originalCubePunctureBoundary,map_add,originalFirstPunctureChain,originalSecondPunctureChain,
    carrierChain_inclusion,carrierChain_inclusion,originalCube_boundary_first_second]

#print axioms originalCubeUChain_boundary
#print axioms originalCubeVChain_boundary
#print axioms originalCubeUVChain_cycle
#print axioms originalCubePunctureBoundary_inclusion
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubePunctureChains001
