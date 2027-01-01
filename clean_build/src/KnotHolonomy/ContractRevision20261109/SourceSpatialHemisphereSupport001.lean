import KnotHolonomy.ContractRevision20261109.SourceSpatialCubeFaceGeometry001
import KnotHolonomy.ContractRevision20261109.SourceCubeRaySupport001

/-! The actual second split of the same cube lands in the two ORIGINAL
sphere hemispherical open sets after the reflected spatial projection.
The common square boundary is supported in their actual intersection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceSpatialHemisphereSupport001
open KnotHolonomy.Dots.SharedGeometry DifferentialGeometry.Topology
open SourceCubeFacetCombinatorics001 SourceCubeFacetSingular001 SourceCubeRayCombinatorics001
open SourceCubeRaySingular001 SourceCubeRaySupport001 SourceAmbientFourCover001
open SourceSpatialCubeFaceGeometry001 SourceSphereHemisphereCover001

def normalNorthSet : Set E4 := {v | 0<v 1 ∨ v 2≠0 ∨ v 3≠0}
def normalSouthSet : Set E4 := {v | v 1<0 ∨ v 2≠0 ∨ v 3≠0}

theorem cubeBitsEvaluation_simplex_mem (n:ℕ) (A:Set E4) (s:CubeSimplexBits n)
    (h:∀t,affineSimplexMap (cubeBitsRealVertex ∘ s) t∈A) :
    cubeBitsEvaluation n (Finsupp.single s 1)∈integralSingularChainsIn n A := by
  rw [cubeBitsEvaluation_single]
  apply Submodule.subset_span
  refine ⟨affineSingularSimplex n (cubeBitsRealVertex ∘ s),?_,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact h t

theorem normalNorthSet_of_positive_coordinate (v:E4) (i:Fin 3) (h:v i.succ=1) :
    v∈normalNorthSet := by
  fin_cases i
  · left; change 0<v 1; change v 1=1 at h; linarith
  · right; left; change v 2≠0; change v 2=1 at h; rw [h]; norm_num
  · right; right; change v 3≠0; change v 3=1 at h; rw [h]; norm_num

theorem normalNorthSet_of_other_negative_coordinate (v:E4) (i:Fin 3)
    (hi:i≠0) (h:v i.succ= -1) : v∈normalNorthSet := by
  fin_cases i
  · exact (hi rfl).elim
  · right; left; change v 2≠0; change v 2= -1 at h; rw [h]; norm_num
  · right; right; change v 3≠0; change v 3= -1 at h; rw [h]; norm_num

theorem originalSpatialNorthFaces_mem :
    originalSpatialNorthFaces∈integralSingularChainsIn 2 normalNorthSet := by
  classical
  simp only [originalSpatialNorthFaces,spatialNorthFaceBits,map_sum,map_zsmul,map_sub]
  apply Submodule.sum_mem
  intro π _
  apply (integralSingularChainsIn 2 normalNorthSet).toAddSubgroup.zsmul_mem
  apply Submodule.sub_mem
  · apply cubeBitsEvaluation_simplex_mem
    intro t
    exact normalNorthSet_of_positive_coordinate _ (π 0) (spatialFirstFace_coordinate π t)
  · split_ifs with h
    · apply cubeBitsEvaluation_simplex_mem
      intro t
      exact normalNorthSet_of_other_negative_coordinate _ (π 2) h (spatialLastFace_coordinate π t)
    · rw [map_zero]
      exact Submodule.zero_mem _

theorem originalSpatialSouthFaces_mem :
    originalSpatialSouthFaces∈integralSingularChainsIn 2 normalSouthSet := by
  rw [originalSpatialSouthFaces_square]
  apply Submodule.neg_mem
  rw [originalPlaneSquare,planeSquareBits,map_sub]
  apply Submodule.sub_mem
  · apply cubeBitsEvaluation_simplex_mem
    intro t
    left
    rw [planeSquareTriangleB_second]
    norm_num
  · apply cubeBitsEvaluation_simplex_mem
    intro t
    left
    rw [planeSquareTriangleA_second]
    norm_num

theorem originalPlaneSquareBoundary_hemisphere_mem :
    originalPlaneSquareBoundary∈integralSingularChainsIn 1 (normalNorthSet∩normalSouthSet) := by
  rw [integralSingularChainsIn_inter]
  constructor
  · have h:=integralSingularChainsIn_boundary 1 normalNorthSet originalSpatialNorthFaces_mem
    rwa [originalSpatialNorthFaces_boundary] at h
  · have h:=integralSingularChainsIn_boundary 1 normalSouthSet originalSpatialSouthFaces_mem
    rw [originalSpatialSouthFaces_boundary] at h
    exact (Submodule.neg_mem_iff _).mp h

theorem normalNorthSet_spatial_ne {v:E4} (h:v∈normalNorthSet) : orientedSpatialPart v≠0 := by
  rcases h with h|h|h
  · exact orientedSpatialPart_ne_of_coordinate 1 (by decide) (ne_of_gt h)
  · exact orientedSpatialPart_ne_of_coordinate 2 (by decide) h
  · exact orientedSpatialPart_ne_of_coordinate 3 (by decide) h

theorem normalSouthSet_spatial_ne {v:E4} (h:v∈normalSouthSet) : orientedSpatialPart v≠0 := by
  rcases h with h|h|h
  · exact orientedSpatialPart_ne_of_coordinate 1 (by decide) (ne_of_lt h)
  · exact orientedSpatialPart_ne_of_coordinate 2 (by decide) h
  · exact orientedSpatialPart_ne_of_coordinate 3 (by decide) h

theorem normalNorthSet_subset_ray : normalNorthSet⊆positiveRaySet∩negativeRaySet := by
  intro v h
  exact ⟨Or.inr (normalNorthSet_spatial_ne h),Or.inr (normalNorthSet_spatial_ne h)⟩
theorem normalSouthSet_subset_ray : normalSouthSet⊆positiveRaySet∩negativeRaySet := by
  intro v h
  exact ⟨Or.inr (normalSouthSet_spatial_ne h),Or.inr (normalSouthSet_spatial_ne h)⟩

theorem ambientProjection_mem_north (p:ambientEquatorOpen) (hp:p.val.val∈normalNorthSet) :
    ambientEquatorProjection p∈sphereNorthOpen := by
  intro he
  have hs:=ambientEquatorSpatial_ne_zero p
  have hi:0<‖orientedSpatialPart p.val.val‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr hs)
  rcases hp with h|h|h
  · have h0:=congrArg (fun q:TauCeti.Sphere2=>(q:EuclideanSpace ℝ (Fin 3)) 0) he
    change ‖orientedSpatialPart p.val.val‖⁻¹ * p.val.val 1= -1 at h0
    nlinarith [mul_pos hi h]
  · have h1:=congrArg (fun q:TauCeti.Sphere2=>(q:EuclideanSpace ℝ (Fin 3)) 1) he
    change ‖orientedSpatialPart p.val.val‖⁻¹ * p.val.val 2=0 at h1
    exact (mul_ne_zero (ne_of_gt hi) h) h1
  · have h2:=congrArg (fun q:TauCeti.Sphere2=>(q:EuclideanSpace ℝ (Fin 3)) 2) he
    change ‖orientedSpatialPart p.val.val‖⁻¹ * (-p.val.val 3)=0 at h2
    exact (mul_ne_zero (ne_of_gt hi) (neg_ne_zero.mpr h)) h2

theorem ambientProjection_mem_south (p:ambientEquatorOpen) (hp:p.val.val∈normalSouthSet) :
    ambientEquatorProjection p∈sphereSouthOpen := by
  intro he
  have hs:=ambientEquatorSpatial_ne_zero p
  have hi:0<‖orientedSpatialPart p.val.val‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr hs)
  rcases hp with h|h|h
  · have h0:=congrArg (fun q:TauCeti.Sphere2=>(q:EuclideanSpace ℝ (Fin 3)) 0) he
    change ‖orientedSpatialPart p.val.val‖⁻¹ * p.val.val 1=1 at h0
    nlinarith [mul_neg_of_pos_of_neg hi h]
  · have h1:=congrArg (fun q:TauCeti.Sphere2=>(q:EuclideanSpace ℝ (Fin 3)) 1) he
    change ‖orientedSpatialPart p.val.val‖⁻¹ * p.val.val 2=0 at h1
    exact (mul_ne_zero (ne_of_gt hi) h) h1
  · have h2:=congrArg (fun q:TauCeti.Sphere2=>(q:EuclideanSpace ℝ (Fin 3)) 2) he
    change ‖orientedSpatialPart p.val.val‖⁻¹ * (-p.val.val 3)=0 at h2
    exact (mul_ne_zero (ne_of_gt hi) (neg_ne_zero.mpr h)) h2

#print axioms originalSpatialNorthFaces_mem
#print axioms originalSpatialSouthFaces_mem
#print axioms ambientProjection_mem_north
#print axioms ambientProjection_mem_south
end KnotHolonomy.ContractRevision20261109.SourceSpatialHemisphereSupport001
