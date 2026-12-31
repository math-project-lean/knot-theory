import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
import KnotHolonomy.Geometry.SurfaceOuterCollarField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open Set Function Manifold IsManifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedCutLevelRegularity
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open Task0304OriginalSurfaceTwoSidedCutCollar

open SurfaceOuterCollarField
open Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar

/-- The public finite-cover curve compatibility and the actual normalized-field
certificate give noncriticality; no selector smoothness is needed. -/
private theorem collar_curve_noncritical
    {X : Type u} [TopologicalSpace X] [ChartedSpace HalfPlane X]
    [IsManifold boundaryModel ∞ X] [T2Space X] [CompactSpace X]
    (f : C^∞⟮boundaryModel, X; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (q : Boundary (S := X))
    (a : ℝ) (ha : 0 ≤ a) (haeps : a < collarWidth f bc) :
    ¬IsCritical f (curve f bc (q, a)) := by
  obtain ⟨c, hc, hqc⟩ := finiteBoundaryCenters_cover f bc q
  have hτpos : 0 < uniformTime f bc := uniformTime_pos f bc
  have haτ : a < uniformTime f bc :=
    lt_trans haeps (collarWidth_spec f bc).2.1
  have ht : a ∈ Icc 0 (2 * uniformTime f bc) := ⟨ha, by linarith⟩
  have hlocal : a ∈ Icc 0 (2 * localTime f bc c) := by
    have htime := uniformTime_lt_localTime f bc hc
    exact ⟨ha, by linarith⟩
  have hW : curve f bc (q, a) ∈ normalizationNeighborhood f bc := by
    rw [curve_eq_localCurve f bc hc q hqc ht]
    exact localCurve_mem_W f bc c q hqc hlocal
  have hdf := (normalizationNeighborhood_spec f bc).2.2 _ hW
  intro hcritical
  have hz : mvfderiv boundaryModel f (curve f bc (q, a)) = 0 :=
    (mvfderiv_eq_zero_iff f _).mpr hcritical
  rw [hz, zero_apply] at hdf
  norm_num at hdf

/-- Keep the supplied original two-sided cut collar and append regularity at its
exact cut level, using the same original curve and actual field certificate. -/
theorem original_surface_retained_cut_level_regularity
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
        ∀ p : S.core.carrier, f p = 1 - a → ¬IsCritical f p := by
  classical
  intro f bc eps qS a ha haeps
  obtain ⟨eta, heta, hetaa, heta_eps, D, hD, hvalue, hretained⟩ :=
    original_surface_reparametrized_two_sided_cut_collar S e a ha haeps
  refine ⟨eta, heta, hetaa, heta_eps, D, hD, hvalue, hretained, ?_⟩
  intro p hp
  have hpU : |(1 - f p) - a| < eta := by
    have hzero : (1 - f p) - a = 0 := by linarith [hp]
    rw [hzero, abs_zero]
    exact heta
  let q := D.symm ⟨p, hpU⟩
  have hcancel := D.apply_symm_apply ⟨p, hpU⟩
  have hvalues := congrArg Subtype.val hcancel
  have hDq : (D q).val = p := hvalues
  have hclock : q.2.val = 0 := by
    have hv := hvalue q
    rw [hDq, hp] at hv
    linarith
  have hpcurve : p = curve f bc (qS q.1, a) := by
    have hd := hD q
    rw [hDq, hclock, add_zero] at hd
    exact hd
  rw [hpcurve]
  exact collar_curve_noncritical f bc (qS q.1) a ha.le haeps

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedCutLevelRegularity
