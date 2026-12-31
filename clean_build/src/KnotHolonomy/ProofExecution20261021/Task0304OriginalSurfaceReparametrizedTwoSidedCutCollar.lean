import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceTwoSidedCutCollar
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open Task0304OriginalSurfaceTwoSidedCutCollar

theorem original_surface_reparametrized_two_sided_cut_collar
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
        ∀ q : Circle × ↥T, f (D q).val ≤ 1 - a ↔ 0 ≤ q.2.val := by
  classical
  intro f bc eps qS a ha haeps
  obtain ⟨eta, heta, hetaa, heta_eps, hcut⟩ :=
    original_surface_two_sided_cut_collar S a ha haeps
  refine ⟨eta, heta, hetaa, heta_eps, ?_⟩
  intro T U
  obtain ⟨D, hD, hvalue, hretained⟩ := hcut
  let q0 : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  have hq (z : Circle) : q0 (e z) = qS z := by
    apply Subtype.ext
    rfl
  let P : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) ((𝓡 1).prod (𝓘(ℝ)))
      (Circle × ↥T) (Circle × ↥T) ∞ :=
    e.prodCongr (Diffeomorph.refl (𝓘(ℝ)) ↥T ∞)
  refine ⟨P.trans D, ?_, ?_, ?_⟩
  · intro q
    change (D (e q.1, q.2)).val = curve f bc (qS q.1, a + q.2.val)
    have h := hD (e q.1, q.2)
    change (D (e q.1, q.2)).val =
      curve f bc (q0 (e q.1), a + q.2.val) at h
    exact h.trans (congrArg
      (fun r : Boundary (S := S.core.carrier) =>
        curve f bc (r, a + q.2.val)) (hq q.1))
  · intro q
    change f (D (e q.1, q.2)).val = 1 - (a + q.2.val)
    exact hvalue (e q.1, q.2)
  · intro q
    change f (D (e q.1, q.2)).val ≤ 1 - a ↔ 0 ≤ q.2.val
    exact hretained (e q.1, q.2)

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
