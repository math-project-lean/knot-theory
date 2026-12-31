import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedCutLevelRegularity
import KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

noncomputable section
open Set Function Manifold IsManifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedNativeAtlas
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open SurfaceRegularSublevelAtlas
open Task0304OriginalSurfaceRetainedCutLevelRegularity

/-- The literal retained subtype carries the existing native regular-sublevel
atlas. Its regularity proof and the complete original cut collar come from one
original package. No oriented surface core is constructed here. -/
theorem original_surface_retained_native_atlas
    (S : CompactOrientedSurface.{u})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  let qS : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map (e z), by
      rw [← S.boundary.wholeBoundary]
      exact ⟨e z, rfl⟩⟩
  ∀ (a : ℝ), 0 < a → a < eps →
    ∃ eta : ℝ, 0 < eta ∧ eta < a ∧ eta < eps - a ∧
      let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
      let U : TopologicalSpace.Opens S.core.carrier :=
        ⟨{p | |(1 - f p) - a| < eta},
          isOpen_lt (((continuous_const.sub f.contMDiff.continuous).sub
            continuous_const).abs) continuous_const⟩
      ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
          (Circle × ↥T) ↥U ∞,
        (∀ q : Circle × ↥T,
          (D q).val = curve f bc (qS q.1, a + q.2.val)) ∧
        (∀ q : Circle × ↥T, f (D q).val = 1 - (a + q.2.val)) ∧
        (∀ q : Circle × ↥T, f (D q).val ≤ 1 - a ↔ 0 ≤ q.2.val) ∧
        ∃ (hb : 1 - a < 1)
          (hregular : ∀ p : S.core.carrier, f p = 1 - a → ¬IsCritical f p),
          let retained : Type u := {p : S.core.carrier // f p ≤ 1 - a}
          letI := nativeSublevelChartedSpace f bc.1 (1 - a) hb hregular
          IsManifold boundaryModel ∞ retained ∧
            CompactSpace retained ∧
            (∀ p : retained, boundaryModel.IsBoundaryPoint p ↔ f p.val = 1 - a) ∧
            (∀ p : retained, boundaryModel.IsInteriorPoint p ↔ f p.val < 1 - a) ∧
            ContMDiff boundaryModel boundaryModel ∞
              (Subtype.val : retained → S.core.carrier) := by
  classical
  intro f bc eps qS a ha haeps
  obtain ⟨eta, heta, hetaa, heta_eps, D, hD, hvalue, hretained, hregular⟩ :=
    original_surface_retained_cut_level_regularity S e a ha haeps
  have hb : 1 - a < 1 := by linarith
  refine ⟨eta, heta, hetaa, heta_eps, D, hD, hvalue, hretained, hb, hregular, ?_⟩
  intro retained
  let _ := nativeSublevelChartedSpace f bc.1 (1 - a) hb hregular
  have hcompact : IsCompact {p : S.core.carrier | f p ≤ 1 - a} :=
    sublevel_isCompact f (1 - a)
  have hcompactSpace : CompactSpace retained := isCompact_iff_compactSpace.mp hcompact
  refine ⟨native_sublevel_isManifold f bc.1 (1 - a) hb hregular,
    hcompactSpace, ?_, ?_,
    native_sublevel_original_inclusion_contMDiff f bc.1 (1 - a) hb hregular⟩
  · intro p
    exact native_sublevel_isBoundaryPoint_iff f bc.1 (1 - a) hb hregular p
  · intro p
    exact native_sublevel_isInteriorPoint_iff f bc.1 (1 - a) hb hregular p

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedNativeAtlas
