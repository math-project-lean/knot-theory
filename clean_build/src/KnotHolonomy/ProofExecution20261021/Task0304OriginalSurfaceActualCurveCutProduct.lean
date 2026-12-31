import KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryClockDiffeomorphism
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceActualCurveCutProduct
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition

/-- The whole native collar product keeps the original boundary clock and atlas. -/
theorem original_surface_actual_curve_cut_product (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  letI := nativeBoundaryChartedSpace (S := S.core.carrier)
  letI : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  letI := nativeTopstripChartedSpace f bc
  let qS : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  ∃ d : Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) boundaryModel
      (Circle × ↥(Set.Icc (0 : ℝ) eps)) (OriginalTopstrip f bc) ∞,
    (∀ z : Circle,
      (d (z, ⟨0, le_rfl, (collarWidth_spec f bc).1.le⟩)).val = S.boundary.map z) ∧
    (∀ q : Circle × ↥(Set.Icc (0 : ℝ) eps), f (d q).val = 1 - q.2.val) ∧
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞ (fun q => (d q).val) ∧
    (∀ q : Circle × ↥(Set.Icc (0 : ℝ) eps),
      (d q).val = curve f bc (qS q.1, q.2.val)) ∧
    (∀ t : ↥(Set.Icc (0 : ℝ) eps),
      {p : S.core.carrier | f p = 1 - t.val} =
        Set.range (fun z : Circle => curve f bc (qS z, t.val))) ∧
    ∀ (a : ℝ) (q : Circle × ↥(Set.Icc (0 : ℝ) eps)),
      f (d q).val ≤ 1 - a ↔ a ≤ q.2.val := by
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
  let qS : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  have hclock (z : Circle) : clock z = qS z := by
    apply Subtype.ext
    exact Task0304OriginalBoundaryClockDiffeomorphism.boundaryClockDiffeomorph_val S z
  have hcurve (q : Circle × ↥(Set.Icc (0 : ℝ) eps)) :
      (d q).val = curve f bc (qS q.1, q.2.val) := by
    change (collarHomeomorph f bc (clock q.1, q.2)).val =
      curve f bc (qS q.1, q.2.val)
    rw [collarHomeomorph_apply_val]
    rw [hclock q.1]
  have hvalue (q : Circle × ↥(Set.Icc (0 : ℝ) eps)) :
      f (d q).val = 1 - q.2.val := by
    change f (coreNativeCollar S.core (clock q.1, q.2)).val = 1 - q.2.val
    exact coreNativeCollar_value S.core (clock q.1, q.2)
  refine ⟨d, ?_, ?_, ?_, hcurve, ?_, ?_⟩
  · intro z
    change (coreNativeCollar S.core
      (clock z, ⟨0, le_rfl, (collarWidth_spec f bc).1.le⟩)).val = S.boundary.map z
    rw [coreNativeCollar_boundary_zero S.core]
    exact Task0304OriginalBoundaryClockDiffeomorphism.boundaryClockDiffeomorph_val S z
  · intro q
    change f (coreNativeCollar S.core (clock q.1, q.2)).val = 1 - q.2.val
    exact coreNativeCollar_value S.core (clock q.1, q.2)
  · exact (nativeTopstrip_inclusion_contMDiff f bc).comp d.contMDiff
  · intro t
    apply Set.ext
    intro p
    constructor
    · intro hp
      change f p = 1 - t.val at hp
      let ps : OriginalTopstrip f bc := ⟨p, by
        change 1 - eps ≤ f p ∧ f p ≤ 1
        constructor <;> linarith [t.property.1, t.property.2]⟩
      let q : Circle × ↥(Set.Icc (0 : ℝ) eps) := d.symm ps
      have hdq : d q = ps := d.toEquiv.apply_symm_apply ps
      have hqt : q.2 = t := by
        apply Subtype.ext
        have hv := hvalue q
        have hdv : (d q).val = p := congrArg Subtype.val hdq
        rw [hdv] at hv
        linarith
      have hc := hcurve q
      rw [hdq] at hc
      change p = curve f bc (qS q.1, q.2.val) at hc
      rw [hqt] at hc
      exact ⟨q.1, hc.symm⟩
    · rintro ⟨z, rfl⟩
      change f (curve f bc (qS z, t.val)) = 1 - t.val
      have hv := hvalue (z, t)
      rw [hcurve (z, t)] at hv
      exact hv
  · intro a q
    rw [hvalue q]
    constructor <;> intro h <;> linarith

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceActualCurveCutProduct
