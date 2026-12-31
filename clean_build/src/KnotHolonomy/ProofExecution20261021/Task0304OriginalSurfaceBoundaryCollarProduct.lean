import KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryClockDiffeomorphism
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceBoundaryCollarProduct
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition

/-- The whole native collar product keeps the original boundary clock and atlas. -/
theorem original_surface_boundary_collar_product (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  letI := nativeBoundaryChartedSpace (S := S.core.carrier)
  letI : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  letI := nativeTopstripChartedSpace f bc
  ∃ d : Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) boundaryModel
      (Circle × ↥(Set.Icc (0 : ℝ) eps)) (OriginalTopstrip f bc) ∞,
    (∀ z : Circle,
      (d (z, ⟨0, le_rfl, (collarWidth_spec f bc).1.le⟩)).val = S.boundary.map z) ∧
    (∀ q : Circle × ↥(Set.Icc (0 : ℝ) eps), f (d q).val = 1 - q.2.val) ∧
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞ (fun q => (d q).val) := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  let _ : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  let _ := nativeTopstripChartedSpace f bc
  let clock :=
    Task0304OriginalBoundaryClockDiffeomorphism.boundaryClockDiffeomorph S
  let d : Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) boundaryModel
      (Circle × ↥(Set.Icc (0 : ℝ) eps)) (OriginalTopstrip f bc) ∞ :=
    (clock.prodCongr
      (Diffeomorph.refl (I := 𝓡∂ 1) (M := ↥(Set.Icc (0 : ℝ) eps)) (n := ∞))).trans
      (coreNativeCollar S.core)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro z
    change (coreNativeCollar S.core
      (clock z, ⟨0, le_rfl, (collarWidth_spec f bc).1.le⟩)).val = S.boundary.map z
    rw [coreNativeCollar_boundary_zero S.core]
    exact Task0304OriginalBoundaryClockDiffeomorphism.boundaryClockDiffeomorph_val S z
  · intro q
    change f (coreNativeCollar S.core (clock q.1, q.2)).val = 1 - q.2.val
    exact coreNativeCollar_value S.core (clock q.1, q.2)
  · exact (nativeTopstrip_inclusion_contMDiff f bc).comp d.contMDiff

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceBoundaryCollarProduct
