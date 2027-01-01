import KnotHolonomy.ContractRevision20261109.SourceSpatialHemisphereSupport001
import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRayChains001
import KnotHolonomy.ContractRevision20261109.SourceOriginalSquareProductRadial001

/-! Literal original spatial cube facets on the ORIGINAL sphere cover.
Both hemisphere chains and the common equator chain are constructed
from the already proved geometric supports. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalSpatialSphereChains001
open KnotHolonomy.Dots.SharedGeometry DifferentialGeometry.Topology
open SourceCubeRaySingular001 SourceCubeRaySupport001 SourceAmbientFourCover001
open SourceOriginalCubePunctureChains001 SourceIntegralCarrierBoundary001
open SourceOriginalCubeRayChains001 SourceSpatialHemisphereSupport001
open SourceSphereHemisphereCover001 SourceOriginalSquareProductRadial001

def rawRayOverlapToActual : C(↥(positiveRaySet∩negativeRaySet),ambientEquatorOpen) where
  toFun v:=⟨⟨v.val,positiveRaySet_subset_puncture v.property.1⟩,v.property⟩
  continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

def normalNorthToRay : C(normalNorthSet,ambientEquatorOpen) :=
  rawRayOverlapToActual.comp (ContinuousMap.inclusion normalNorthSet_subset_ray)
def normalSouthToRay : C(normalSouthSet,ambientEquatorOpen) :=
  rawRayOverlapToActual.comp (ContinuousMap.inclusion normalSouthSet_subset_ray)
def normalBothToRay : C(↥(normalNorthSet∩normalSouthSet),ambientEquatorOpen) :=
  normalNorthToRay.comp (ContinuousMap.inclusion inter_subset_left)

def normalNorthToSphere : C(normalNorthSet,sphereNorthOpen) where
  toFun v:=⟨ambientEquatorProjection (normalNorthToRay v),ambientProjection_mem_north _ v.property⟩
  continuous_toFun:=(ambientEquatorProjection.continuous.comp normalNorthToRay.continuous).subtype_mk _
def normalSouthToSphere : C(normalSouthSet,sphereSouthOpen) where
  toFun v:=⟨ambientEquatorProjection (normalSouthToRay v),ambientProjection_mem_south _ v.property⟩
  continuous_toFun:=(ambientEquatorProjection.continuous.comp normalSouthToRay.continuous).subtype_mk _
def normalBothToSphere : C(↥(normalNorthSet∩normalSouthSet),sphereEquatorOpen) where
  toFun v:=⟨ambientEquatorProjection (normalBothToRay v),
    ambientProjection_mem_north _ v.property.1,ambientProjection_mem_south _ v.property.2⟩
  continuous_toFun:=(ambientEquatorProjection.continuous.comp normalBothToRay.continuous).subtype_mk _

def normalNorthCarrier : (integralSingularChains normalNorthSet).X 2 :=
  carrierChain 2 normalNorthSet originalSpatialNorthFaces originalSpatialNorthFaces_mem
def normalSouthCarrier : (integralSingularChains normalSouthSet).X 2 :=
  carrierChain 2 normalSouthSet originalSpatialSouthFaces originalSpatialSouthFaces_mem
def normalBothCarrier : (integralSingularChains ↥(normalNorthSet∩normalSouthSet)).X 1 :=
  carrierChain 1 (normalNorthSet∩normalSouthSet) originalPlaneSquareBoundary
    originalPlaneSquareBoundary_hemisphere_mem

theorem normalNorthCarrier_boundary :
    (integralSingularChains normalNorthSet).d 2 1 normalNorthCarrier=
      (integralSingularChainMap (ContinuousMap.inclusion
        (inter_subset_left:normalNorthSet∩normalSouthSet⊆normalNorthSet))).f 1 normalBothCarrier := by
  have hp:=integralSingularChainsIn_mono 1
    (inter_subset_left:normalNorthSet∩normalSouthSet⊆normalNorthSet)
      originalPlaneSquareBoundary_hemisphere_mem
  unfold normalNorthCarrier normalBothCarrier
  rw [carrierChain_boundary 1 normalNorthSet _ _ originalSpatialNorthFaces_mem hp
    originalSpatialNorthFaces_boundary,carrierChain_subset 1 inter_subset_left _
      originalPlaneSquareBoundary_hemisphere_mem hp]

theorem normalSouthCarrier_boundary :
    (integralSingularChains normalSouthSet).d 2 1 normalSouthCarrier=
      -(integralSingularChainMap (ContinuousMap.inclusion
        (inter_subset_right:normalNorthSet∩normalSouthSet⊆normalSouthSet))).f 1 normalBothCarrier := by
  have hp:=integralSingularChainsIn_mono 1
    (inter_subset_right:normalNorthSet∩normalSouthSet⊆normalSouthSet)
      originalPlaneSquareBoundary_hemisphere_mem
  unfold normalSouthCarrier normalBothCarrier
  rw [carrierChain_boundary 1 normalSouthSet _ (-originalPlaneSquareBoundary)
    originalSpatialSouthFaces_mem ((integralSingularChainsIn 1 normalSouthSet).neg_mem hp)
      originalSpatialSouthFaces_boundary,carrierChain_neg,carrierChain_subset 1 inter_subset_right _
        originalPlaneSquareBoundary_hemisphere_mem hp]

theorem normalBothCarrier_cycle :
    (integralSingularChains ↥(normalNorthSet∩normalSouthSet)).d 1 0 normalBothCarrier=0 := by
  unfold normalBothCarrier
  rw [carrierChain_boundary 0 (normalNorthSet∩normalSouthSet) originalPlaneSquareBoundary 0
    originalPlaneSquareBoundary_hemisphere_mem ((integralSingularChainsIn 0 _).zero_mem)
      originalPlaneSquareBoundary_cycle,carrierChain_zero]

def sphereCubeNorthChainI : (integralSingularChains sphereNorthOpen).X 2 :=
  (integralSingularChainMap normalNorthToSphere).f 2 normalNorthCarrier
def sphereCubeSouthChainI : (integralSingularChains sphereSouthOpen).X 2 :=
  (integralSingularChainMap normalSouthToSphere).f 2 normalSouthCarrier
def sphereCubeEquatorChainI : (integralSingularChains sphereEquatorOpen).X 1 :=
  (integralSingularChainMap normalBothToSphere).f 1 normalBothCarrier

theorem sphereCubeNorthChainI_boundary :
    (integralSingularChains sphereNorthOpen).d 2 1 sphereCubeNorthChainI=
      (integralSingularChainMap sphereEquatorNorthInclusion).f 1 sphereCubeEquatorChainI := by
  rw [sphereCubeNorthChainI,←integralSingularChainMap_boundary,normalNorthCarrier_boundary,
    sphereCubeEquatorChainI,integralChainMap_comp_apply,integralChainMap_comp_apply]
  rfl

theorem sphereCubeSouthChainI_boundary :
    (integralSingularChains sphereSouthOpen).d 2 1 sphereCubeSouthChainI=
      -(integralSingularChainMap sphereEquatorSouthInclusion).f 1 sphereCubeEquatorChainI := by
  rw [sphereCubeSouthChainI,←integralSingularChainMap_boundary,normalSouthCarrier_boundary,
    map_neg,sphereCubeEquatorChainI,integralChainMap_comp_apply,integralChainMap_comp_apply]
  rfl

theorem sphereCubeEquatorChainI_cycle :
    (integralSingularChains sphereEquatorOpen).d 1 0 sphereCubeEquatorChainI=0 := by
  rw [sphereCubeEquatorChainI,←integralSingularChainMap_boundary,normalBothCarrier_cycle,map_zero]

theorem originalRayUVChain_actual_faces :
    (integralSingularChainMap normalNorthToRay).f 2 normalNorthCarrier+
      (integralSingularChainMap normalSouthToRay).f 2 normalSouthCarrier=originalRayUVChain := by
  apply integralSingularChainInclusion_injective 2 (RU∩RV)
  rw [originalRayUVChain,carrierChain_inclusion]
  apply integralSingularChainInclusion_injective 2 originalPunctureSet
  rw [raySpatialPunctureChain,carrierChain_inclusion,map_add,map_add]
  let iP:C(AmbientFourPuncture,E4):=⟨fun p=>p.val,continuous_subtype_val⟩
  change (integralSingularChainMap iP).f 2
      ((integralSingularChainMap (ContinuousMap.subtypeVal ambientEquatorOpen)).f 2
        ((integralSingularChainMap normalNorthToRay).f 2 normalNorthCarrier))+
    (integralSingularChainMap iP).f 2
      ((integralSingularChainMap (ContinuousMap.subtypeVal ambientEquatorOpen)).f 2
        ((integralSingularChainMap normalSouthToRay).f 2 normalSouthCarrier))=_
  rw [integralChainMap_comp_apply,integralChainMap_comp_apply,
    integralChainMap_comp_apply,integralChainMap_comp_apply]
  change (integralSingularChainMap (singularSubspaceInclusion normalNorthSet)).f 2 normalNorthCarrier+
    (integralSingularChainMap (singularSubspaceInclusion normalSouthSet)).f 2 normalSouthCarrier=_
  rw [normalNorthCarrier,normalSouthCarrier,carrierChain_inclusion,carrierChain_inclusion,
    originalSpatialBoundary_split]

theorem sphereCubeNorthChainI_ambient :
    (integralSingularChainMap (singularSubspaceInclusion sphereNorthOpen)).f 2 sphereCubeNorthChainI=
      (integralSingularChainMap ambientEquatorProjection).f 2
        ((integralSingularChainMap normalNorthToRay).f 2 normalNorthCarrier) := by
  rw [sphereCubeNorthChainI,integralChainMap_comp_apply,integralChainMap_comp_apply]
  rfl

theorem sphereCubeSouthChainI_ambient :
    (integralSingularChainMap (singularSubspaceInclusion sphereSouthOpen)).f 2 sphereCubeSouthChainI=
      (integralSingularChainMap ambientEquatorProjection).f 2
        ((integralSingularChainMap normalSouthToRay).f 2 normalSouthCarrier) := by
  rw [sphereCubeSouthChainI,integralChainMap_comp_apply,integralChainMap_comp_apply]
  rfl

theorem sphereCube_actual_chain :
    (integralSingularChainMap (singularSubspaceInclusion sphereNorthOpen)).f 2 sphereCubeNorthChainI+
      (integralSingularChainMap (singularSubspaceInclusion sphereSouthOpen)).f 2 sphereCubeSouthChainI=
        (integralSingularChainMap ambientEquatorProjection).f 2 originalRayUVChain := by
  rw [sphereCubeNorthChainI_ambient,sphereCubeSouthChainI_ambient,
    ←map_add,originalRayUVChain_actual_faces]

#print axioms sphereCubeNorthChainI_boundary
#print axioms sphereCubeSouthChainI_boundary
#print axioms sphereCube_actual_chain
end KnotHolonomy.ContractRevision20261109.SourceOriginalSpatialSphereChains001
