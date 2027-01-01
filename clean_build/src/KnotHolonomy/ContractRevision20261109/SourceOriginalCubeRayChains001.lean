import KnotHolonomy.ContractRevision20261109.SourceCubeRaySupport001

/-! Actual carriers of the same original cube on the two ACTUAL ray
complements and their overlap. Their sum is the earlier original
puncture cycle by injectivity of the unchanged singular inclusion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRayChains001
open KnotHolonomy.Dots.SharedGeometry DifferentialGeometry.Topology
open SourceCubeRaySingular001 SourceCubeRaySupport001 SourceAmbientFourCover001
open SourceOriginalCubePunctureChains001 SourceIntegralCarrierBoundary001

abbrev RU : Set AmbientFourPuncture := ambientPositiveOpen
abbrev RV : Set AmbientFourPuncture := ambientNegativeOpen

theorem positiveRay_puncture_mem :
    originalPositiveRayFacets∈integralSingularChainsIn 3 originalPunctureSet :=
  integralSingularChainsIn_mono 3 positiveRaySet_subset_puncture originalPositiveRayFacets_mem
theorem negativeRay_puncture_mem :
    originalNegativeRayFacets∈integralSingularChainsIn 3 originalPunctureSet :=
  integralSingularChainsIn_mono 3 negativeRaySet_subset_puncture originalNegativeRayFacets_mem
theorem spatialBoundary_puncture_mem :
    originalSpatialBoundary∈integralSingularChainsIn 2 originalPunctureSet :=
  integralSingularChainsIn_mono 2 (inter_subset_left.trans positiveRaySet_subset_puncture)
    originalSpatialBoundary_ray_mem

def rayPositivePunctureChain : (integralSingularChains AmbientFourPuncture).X 3 :=
  carrierChain 3 originalPunctureSet originalPositiveRayFacets positiveRay_puncture_mem
def rayNegativePunctureChain : (integralSingularChains AmbientFourPuncture).X 3 :=
  carrierChain 3 originalPunctureSet originalNegativeRayFacets negativeRay_puncture_mem
def raySpatialPunctureChain : (integralSingularChains AmbientFourPuncture).X 2 :=
  carrierChain 2 originalPunctureSet originalSpatialBoundary spatialBoundary_puncture_mem

theorem rayPositivePunctureChain_boundary :
    (integralSingularChains AmbientFourPuncture).d 3 2 rayPositivePunctureChain=
      raySpatialPunctureChain :=
  carrierChain_boundary 2 originalPunctureSet _ _ positiveRay_puncture_mem
    spatialBoundary_puncture_mem originalPositiveRayFacets_boundary

theorem rayNegativePunctureChain_boundary :
    (integralSingularChains AmbientFourPuncture).d 3 2 rayNegativePunctureChain=
      -raySpatialPunctureChain := by
  change (integralSingularChains OriginalPuncture).d 3 2 rayNegativePunctureChain=
    -raySpatialPunctureChain
  unfold rayNegativePunctureChain raySpatialPunctureChain
  rw [carrierChain_boundary 2 originalPunctureSet _ (-originalSpatialBoundary)
    negativeRay_puncture_mem ((integralSingularChainsIn 2 originalPunctureSet).neg_mem
      spatialBoundary_puncture_mem) originalNegativeRayFacets_boundary,carrierChain_neg]

theorem raySpatialPunctureChain_cycle :
    (integralSingularChains AmbientFourPuncture).d 2 1 raySpatialPunctureChain=0 := by
  change (integralSingularChains OriginalPuncture).d 2 1 raySpatialPunctureChain=0
  unfold raySpatialPunctureChain
  rw [carrierChain_boundary 1 originalPunctureSet originalSpatialBoundary 0
    spatialBoundary_puncture_mem ((integralSingularChainsIn 1 originalPunctureSet).zero_mem)
    originalSpatialBoundary_cycle,carrierChain_zero]

theorem rayPositivePunctureChain_mem :
    rayPositivePunctureChain∈integralSingularChainsIn 3 RU :=
  carrierChain_subspace_support 3 positiveRaySet originalPunctureSet
    originalPositiveRayFacets originalPositiveRayFacets_mem positiveRay_puncture_mem
theorem rayNegativePunctureChain_mem :
    rayNegativePunctureChain∈integralSingularChainsIn 3 RV :=
  carrierChain_subspace_support 3 negativeRaySet originalPunctureSet
    originalNegativeRayFacets originalNegativeRayFacets_mem negativeRay_puncture_mem
theorem raySpatialPunctureChain_mem :
    raySpatialPunctureChain∈integralSingularChainsIn 2 (RU∩RV) :=
  carrierChain_subspace_support 2 (positiveRaySet∩negativeRaySet) originalPunctureSet
    originalSpatialBoundary originalSpatialBoundary_ray_mem spatialBoundary_puncture_mem

def originalRayUChain : (integralSingularChains RU).X 3 :=
  carrierChain 3 RU rayPositivePunctureChain rayPositivePunctureChain_mem
def originalRayVChain : (integralSingularChains RV).X 3 :=
  carrierChain 3 RV rayNegativePunctureChain rayNegativePunctureChain_mem
def originalRayUVChain : (integralSingularChains ambientEquatorOpen).X 2 :=
  carrierChain 2 (RU∩RV) raySpatialPunctureChain raySpatialPunctureChain_mem

theorem originalRayUVChain_cycle :
    (integralSingularChains ambientEquatorOpen).d 2 1 originalRayUVChain=0 := by
  change (integralSingularChains ↥(RU∩RV)).d 2 1 originalRayUVChain=0
  unfold originalRayUVChain
  rw [carrierChain_boundary 1 (RU∩RV) raySpatialPunctureChain 0
    raySpatialPunctureChain_mem ((integralSingularChainsIn 1 _).zero_mem)
    raySpatialPunctureChain_cycle,carrierChain_zero]

theorem originalRayUChain_boundary :
    (integralSingularChains RU).d 3 2 originalRayUChain=
      (integralSingularChainMap (ContinuousMap.inclusion
        (inter_subset_left : RU∩RV⊆RU))).f 2 originalRayUVChain := by
  have hp:=integralSingularChainsIn_mono 2 (inter_subset_left : RU∩RV⊆RU)
    raySpatialPunctureChain_mem
  unfold originalRayUChain originalRayUVChain
  rw [carrierChain_boundary 2 RU rayPositivePunctureChain raySpatialPunctureChain
    rayPositivePunctureChain_mem hp rayPositivePunctureChain_boundary,
    carrierChain_subset 2 inter_subset_left _ raySpatialPunctureChain_mem hp]

theorem originalRayVChain_boundary :
    (integralSingularChains RV).d 3 2 originalRayVChain=
      -(integralSingularChainMap (ContinuousMap.inclusion
        (inter_subset_right : RU∩RV⊆RV))).f 2 originalRayUVChain := by
  have hp:=integralSingularChainsIn_mono 2 (inter_subset_right : RU∩RV⊆RV)
    raySpatialPunctureChain_mem
  unfold originalRayVChain originalRayUVChain
  rw [carrierChain_boundary 2 RV rayNegativePunctureChain (-raySpatialPunctureChain)
    rayNegativePunctureChain_mem ((integralSingularChainsIn 2 RV).neg_mem hp)
    rayNegativePunctureChain_boundary,carrierChain_neg,
    carrierChain_subset 2 inter_subset_right _ raySpatialPunctureChain_mem hp]

theorem rayPunctureSum_original :
    rayPositivePunctureChain+rayNegativePunctureChain=originalCubePunctureBoundary := by
  apply integralSingularChainInclusion_injective 3 originalPunctureSet
  rw [map_add,rayPositivePunctureChain,rayNegativePunctureChain,carrierChain_inclusion,
    carrierChain_inclusion,originalCubePunctureBoundary_inclusion,originalCube_boundary_ray_split]

#print axioms originalRayUChain_boundary
#print axioms originalRayVChain_boundary
#print axioms rayPunctureSum_original
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRayChains001
