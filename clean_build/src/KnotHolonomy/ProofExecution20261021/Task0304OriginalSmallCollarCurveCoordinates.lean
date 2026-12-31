import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceActualCurveCutProduct

/-!
# Small open collars in the coordinates of the original actual curve

The superlevel set of the original relative function is open and every point
in it lies on the original curve at a nonnegative time strictly below delta.
The accepted whole-collar level-set theorem supplies the original boundary
clock; the surface, atlas and curve are unchanged.
-/
noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSmallCollarCurveCoordinates

open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition

/-- Every point in the small open superlevel collar has original curve coordinates. -/
theorem original_surface_small_collar_curve_coordinates (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  let q0 : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  ∀ (delta : ℝ), 0 < delta → delta < eps →
    IsOpen {p : S.core.carrier | 1 - delta < f p} ∧
    ∀ p ∈ {p : S.core.carrier | 1 - delta < f p},
      ∃ (z : Circle) (t : ↥(Set.Icc (0 : ℝ) eps)),
        t.val < delta ∧ p = curve f bc (q0 z, t.val) := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  let q0 : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  change ∀ (delta : ℝ), 0 < delta → delta < eps →
    IsOpen {p : S.core.carrier | 1 - delta < f p} ∧
    ∀ p ∈ {p : S.core.carrier | 1 - delta < f p},
      ∃ (z : Circle) (t : ↥(Set.Icc (0 : ℝ) eps)),
        t.val < delta ∧ p = curve f bc (q0 z, t.val)
  intro delta _hdelta hdeltaeps
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  let _ : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  let _ := nativeTopstripChartedSpace f bc
  obtain ⟨_d, _hzero, _hvalue, _hambient, _hcurve, hlevel, _hretained⟩ :=
    Task0304OriginalSurfaceActualCurveCutProduct.original_surface_actual_curve_cut_product S
  constructor
  · exact isOpen_lt continuous_const f.contMDiff.continuous
  · intro p hp
    have hp' : 1 - delta < f p := hp
    let t : ↥(Set.Icc (0 : ℝ) eps) :=
      ⟨1 - f p, sub_nonneg.mpr (relative_f_le_one bc p), by linarith⟩
    have ht : t.val < delta := by
      dsimp only [t]
      linarith
    have hpLevel : p ∈ {p : S.core.carrier | f p = 1 - t.val} := by
      change f p = 1 - t.val
      dsimp only [t]
      ring
    rw [hlevel t] at hpLevel
    obtain ⟨z, hz⟩ := hpLevel
    exact ⟨z, t, ht, hz.symm⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSmallCollarCurveCoordinates
