import KnotHolonomy.Dots.Development.ImmersedCobordism.LocalBlowupHalfspaceAtlas

/-! # Actual attachment regularity in the common half-space model -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem realBlowdown_halfspace_smooth : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ realBlowdown := by
  simpa only [Function.comp_id] using realBlowdown_smooth.comp localBlowup_model_inverse_smooth

theorem normalizedSiteBlowdown_halfspace_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (normalizedSiteBlowdown s) := by
  simpa only [Function.comp_id] using (normalizedSiteBlowdown_smooth s).comp localBlowup_model_inverse_smooth

theorem normalizedAttachment_inverse_halfspace_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    ContMDiffOn 𝓘(ℝ, E4) (𝓡∂ 4) ∞ (blowupAttachment (normalizedSiteChart s)).symm
      (blowupAttachment (normalizedSiteChart s)).target := by
  simpa only [Function.id_comp] using localBlowup_model_forward_smooth.comp_contMDiffOn
    (normalizedAttachment_inverse_smooth s)

/-- Smoothness of the unchanged exterior's literal E4 inclusion. -/
theorem globalExterior_value_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (fun q : globalExteriorOpen d => (q.val : E4)) :=
  (puncturedSpace_inclusion_immersion d).contMDiff.comp (contMDiff_subtype_val (U := globalExteriorOpen d))

theorem globalLocalValue_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (fun x : globalLocalOpen d y => globalLocalMap d ⟨y, x⟩) :=
  (normalizedSiteBlowdown_halfspace_smooth (disjointDoublePointSites d y)).comp
    (contMDiff_subtype_val (U := globalLocalOpen d y))

/-- The actual local blowdown is smooth into the old half-space shell before any global atlas is claimed. -/
theorem globalLocalShell_piece_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x : globalLocalOpen d y => globalLocalShellMap d ⟨y, x⟩) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSpace_inclusion_immersion d)]
  exact ⟨(globalLocalShellMap_continuous d).comp continuous_sigmaMk, globalLocalValue_smooth d y⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
