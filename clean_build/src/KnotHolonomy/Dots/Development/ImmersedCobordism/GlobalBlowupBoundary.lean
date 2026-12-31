import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowdownSmoothness

/-! # The intrinsic boundary is exactly the unchanged original boundary

No extra boundary appears in the local blow-up pieces: their proved model-change
identity is a Diffeomorph from the original boundaryless complex model.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

instance localBlowup_halfspaceBoundaryless : BoundarylessManifold (𝓡∂ 4) LocalBlowup :=
  localBlowupModelChange.boundarylessManifold (by simp)

theorem oldShell_interior_iff (d : ImmersedDisk K) (q : PuncturedSpace d) :
    (𝓡∂ 4).IsInteriorPoint q ↔ (q : E4) ∈ interior (PuncturedSpace d) :=
  HalfspaceAtlas.isInteriorPoint_iff
    (shellCharts (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target)
    (shellCharts_cover (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target) q

theorem oldShell_boundary_iff (d : ImmersedDisk K) (q : PuncturedSpace d) :
    (𝓡∂ 4).IsBoundaryPoint q ↔ (q : E4) ∈ frontier (PuncturedSpace d) :=
  HalfspaceAtlas.isBoundaryPoint_iff
    (shellCharts (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target)
    (shellCharts_cover (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target) q

theorem globalExterior_boundary_iff (d : ImmersedDisk K) (q : globalExteriorOpen d) :
    (𝓡∂ 4).IsBoundaryPoint (globalExteriorInclusion d q) ↔ (𝓡∂ 4).IsBoundaryPoint q.val := by
  have h := Set.ext_iff.mp ((globalExteriorDiffeomorph d).preimage_boundary (by simp)) q
  have hv : (𝓡∂ 4).IsBoundaryPoint (globalExteriorDiffeomorph d q) ↔
      (𝓡∂ 4).IsBoundaryPoint (globalExteriorInclusion d q) := by
    simpa only [globalExteriorDiffeomorph_value] using
      ((𝓡∂ 4).isBoundaryPoint_iff_isBoundaryPoint_val (x := globalExteriorDiffeomorph d q))
  exact hv.symm.trans (h.trans ((𝓡∂ 4).isBoundaryPoint_iff_isBoundaryPoint_val (x := q)))

/-- Every actual local piece lies in the intrinsic interior of the global manifold. -/
theorem globalLocalSite_interior (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    (𝓡∂ 4).IsInteriorPoint (globalLocalSiteInclusion d y x) := by
  have hx : (𝓡∂ 4).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have h := Set.ext_iff.mp ((globalLocalSiteDiffeomorph d y).preimage_interior (by simp)) x
  have hi : (𝓡∂ 4).IsInteriorPoint (globalLocalSiteDiffeomorph d y x) := h.mpr hx
  have hv := ((𝓡∂ 4).isInteriorPoint_iff_isInteriorPoint_val (x := globalLocalSiteDiffeomorph d y x)).mp hi
  simpa only [globalLocalSiteDiffeomorph_value] using hv

/-- The actual smooth blowdown preserves and reflects the entire intrinsic boundary stratum. -/
theorem globalBlowdown_boundary_iff (d : ImmersedDisk K) (z : GlobalBlowup d) :
    (𝓡∂ 4).IsBoundaryPoint z ↔ (𝓡∂ 4).IsBoundaryPoint (globalBlowdownToShell d z) := by
  obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d z
  cases a with
  | inl q => exact globalExterior_boundary_iff d q
  | inr a =>
    obtain ⟨y, x⟩ := a
    have hl := globalLocalSite_interior d y x
    have hr : (𝓡∂ 4).IsInteriorPoint (globalBlowdownToShell d (globalLocalSiteInclusion d y x)) :=
      (oldShell_interior_iff d _).mpr (globalLocalMap_mem_shell_interior d ⟨y, x⟩)
    exact iff_of_false (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mp hl)
      (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mp hr)

theorem globalBlowdown_boundary_preimage (d : ImmersedDisk K) :
    globalBlowdownToShell d ⁻¹' (𝓡∂ 4).boundary (PuncturedSpace d) = (𝓡∂ 4).boundary (GlobalBlowup d) := by
  ext z
  exact (globalBlowdown_boundary_iff d z).symm

theorem globalBlowdown_boundary_image (d : ImmersedDisk K) :
    globalBlowdownToShell d '' (𝓡∂ 4).boundary (GlobalBlowup d) = (𝓡∂ 4).boundary (PuncturedSpace d) := by
  rw [← globalBlowdown_boundary_preimage]
  exact Set.image_preimage_eq _ (globalBlowdownToShell_surjective d)

/-- The intrinsic global boundary is exactly the literal old boundary embedded through the exterior. -/
theorem globalBoundary_eq_oldBoundaryRange (d : ImmersedDisk K) :
    (𝓡∂ 4).boundary (GlobalBlowup d) =
      range (fun p : frontier (PuncturedSpace d) => globalExteriorInclusion d (globalOldBoundaryPoint d p)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d z
    cases a with
    | inl q =>
      have hq := (globalExterior_boundary_iff d q).mp hz
      have hp := (oldShell_boundary_iff d q.val).mp hq
      exact ⟨⟨q.val, hp⟩, rfl⟩
    | inr a =>
      obtain ⟨y, x⟩ := a
      exact (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mp (globalLocalSite_interior d y x) hz).elim
  · rintro ⟨p, rfl⟩
    apply (globalExterior_boundary_iff d (globalOldBoundaryPoint d p)).mpr
    exact (oldShell_boundary_iff d _).mpr p.property

end KnotHolonomy.Dots.Development.ImmersedCobordism
