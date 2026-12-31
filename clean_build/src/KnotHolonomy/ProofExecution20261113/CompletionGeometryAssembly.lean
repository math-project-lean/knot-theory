import KnotHolonomy.ProofExecution20261113.CompletionAmbientOrientation
import KnotHolonomy.ProofExecution20261113.CompletionSourceOrientation
import KnotHolonomy.ProofExecution20261113.CompletionSurfaceSmoothEmbedding

/-! B115 assembly draft. Pending parent qualification and strict verification. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology IsManifold
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix Classical
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionGeometryAssembly
run_cmd do let e ← IO.getStderr; e.putStrLn "B115:BEGIN:NOT_PASS"; e.flush

/-- The actual full record on the original carriers and the two selected atlases. -/
noncomputable def geometryData : ∀ {K : Representative} (d : ImmersedDisk K), Completion.Geometry d :=
  fun {K} d =>
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    letI := S.charts
    letI := S.manifold
    ({
      ambientT2 := (CompletionAttachTopology.completed_original_spaces d).1
      ambientSecondCountable := (CompletionAttachTopology.completed_original_spaces d).2.1
      ambientCharts := A.charts
      ambientManifold := A.manifold
      surfaceT2 := (CompletionAttachTopology.completed_original_spaces d).2.2.1
      surfaceSecondCountable := (CompletionAttachTopology.completed_original_spaces d).2.2.2
      surfaceCharts := S.charts
      surfaceManifold := S.manifold
      surfaceEmbedding := CompletionSurfaceSmoothEmbedding.surfaceMap_smooth_embedding d
      surfaceClosed := (CompletionSurfaceTopology.completion_surface_closed_embedding d).isClosed_range
      ambientOrientation := CompletionAmbientOrientation.ambientOrientationData d
      surfaceOrientation := CompletionSourceOrientation.surfaceOrientationData d
      ambientCore_smooth := A.core_smooth
      surfaceCore_smooth := S.core_smooth
      ambientCore_immersion := CompletionNativeImmersions.ambientCore_immersion d
      surfaceCore_immersion := CompletionNativeImmersions.surfaceCore_immersion d
      outerSeam_immersion := CompletionNativeImmersions.outerSeam_immersion d
      innerSeam_immersion := CompletionNativeImmersions.innerSeam_immersion d
      outerSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).1
      innerSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).2.1
      outerSurfaceSeam_immersion := CompletionNativeImmersions.outerSurfaceSeam_immersion d
      innerSurfaceSeam_immersion := CompletionNativeImmersions.innerSurfaceSeam_immersion d
      outerSurfaceSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).2.2.1
      innerSurfaceSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).2.2.2
      outerOpenEnd_immersion := CompletionNativeImmersions.outerOpenEnd_immersion d
      innerOpenEnd_immersion := CompletionNativeImmersions.innerOpenEnd_immersion d
      outerOpenEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).1
      innerOpenEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).2.1
      outerOpenSurfaceEnd_immersion := CompletionNativeImmersions.outerOpenSurfaceEnd_immersion d
      innerOpenSurfaceEnd_immersion := CompletionNativeImmersions.innerOpenSurfaceEnd_immersion d
      outerOpenSurfaceEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).2.2.1
      innerOpenSurfaceEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).2.2.2
      outerOpenEnd_surface_preimage := (CompletionSurfaceTopology.completion_end_surface_preimages d).1
      innerOpenEnd_surface_preimage := (CompletionSurfaceTopology.completion_end_surface_preimages d).2
      ambientOrientation_core := CompletionAmbientOrientation.ambientOrientation_core d
      surfaceOrientation_core := CompletionSourceOrientation.surfaceOrientation_core d
    } : Completion.Geometry d)

/-- Exposes the entire literal dependent record, including both selected orientations. -/
theorem geometryData_full_value :
    @geometryData = (fun (K : Representative) (d : ImmersedDisk K) =>
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    letI := S.charts
    letI := S.manifold
    ({
      ambientT2 := (CompletionAttachTopology.completed_original_spaces d).1
      ambientSecondCountable := (CompletionAttachTopology.completed_original_spaces d).2.1
      ambientCharts := A.charts
      ambientManifold := A.manifold
      surfaceT2 := (CompletionAttachTopology.completed_original_spaces d).2.2.1
      surfaceSecondCountable := (CompletionAttachTopology.completed_original_spaces d).2.2.2
      surfaceCharts := S.charts
      surfaceManifold := S.manifold
      surfaceEmbedding := CompletionSurfaceSmoothEmbedding.surfaceMap_smooth_embedding d
      surfaceClosed := (CompletionSurfaceTopology.completion_surface_closed_embedding d).isClosed_range
      ambientOrientation := CompletionAmbientOrientation.ambientOrientationData d
      surfaceOrientation := CompletionSourceOrientation.surfaceOrientationData d
      ambientCore_smooth := A.core_smooth
      surfaceCore_smooth := S.core_smooth
      ambientCore_immersion := CompletionNativeImmersions.ambientCore_immersion d
      surfaceCore_immersion := CompletionNativeImmersions.surfaceCore_immersion d
      outerSeam_immersion := CompletionNativeImmersions.outerSeam_immersion d
      innerSeam_immersion := CompletionNativeImmersions.innerSeam_immersion d
      outerSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).1
      innerSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).2.1
      outerSurfaceSeam_immersion := CompletionNativeImmersions.outerSurfaceSeam_immersion d
      innerSurfaceSeam_immersion := CompletionNativeImmersions.innerSurfaceSeam_immersion d
      outerSurfaceSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).2.2.1
      innerSurfaceSeam_openEmbedding := (CompletionSeamTopology.completion_seam_open_embeddings d).2.2.2
      outerOpenEnd_immersion := CompletionNativeImmersions.outerOpenEnd_immersion d
      innerOpenEnd_immersion := CompletionNativeImmersions.innerOpenEnd_immersion d
      outerOpenEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).1
      innerOpenEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).2.1
      outerOpenSurfaceEnd_immersion := CompletionNativeImmersions.outerOpenSurfaceEnd_immersion d
      innerOpenSurfaceEnd_immersion := CompletionNativeImmersions.innerOpenSurfaceEnd_immersion d
      outerOpenSurfaceEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).2.2.1
      innerOpenSurfaceEnd_openEmbedding := (CompletionSeamTopology.completion_positive_end_open_embeddings d).2.2.2
      outerOpenEnd_surface_preimage := (CompletionSurfaceTopology.completion_end_surface_preimages d).1
      innerOpenEnd_surface_preimage := (CompletionSurfaceTopology.completion_end_surface_preimages d).2
      ambientOrientation_core := CompletionAmbientOrientation.ambientOrientation_core d
      surfaceOrientation_core := CompletionSourceOrientation.surfaceOrientation_core d
    } : Completion.Geometry d)) := rfl

theorem actualGeometry_exists : ∀ (K : Representative) (d : ImmersedDisk K),
    Nonempty (Completion.Geometry d) :=
  fun K d => ⟨geometryData d⟩

theorem actualGeometry_goal : Completion.GeometryGoal := actualGeometry_exists

run_cmd do let e ← IO.getStderr; e.putStrLn "B115:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionGeometryAssembly
