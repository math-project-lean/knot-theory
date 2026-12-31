import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalPieceDiffeomorphisms

/-! # Actual global smoothness of the already constructed proper blowdown -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalPieceChart_blowdown_inverse_smooth (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (globalBlowdown d ∘ (globalPieceChart d a).symm)
      (globalPieceChart d a).target := by
  cases a with
  | inl a => exact globalOldChartInverseValue_smooth d a
  | inr a =>
    obtain ⟨y, x⟩ := a
    exact (globalLocalValue_smooth d y).comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡∂ 4) (n := ∞) (x := x))

/-- The function is the previously constructed literal quotient blowdown, now proved C∞. -/
theorem globalBlowdown_smooth (d : ImmersedDisk K) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (globalBlowdown d) := by
  intro x
  obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d x
  let c := globalPieceChart d a
  have hx : globalBlowupQuotient d a ∈ c.source := globalPieceChart_mem_source d a
  have hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hi := (globalPieceChart_blowdown_inverse_smooth d a).contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  apply (hi.comp (globalBlowupQuotient d a) (contMDiffAt_of_mem_maximalAtlas hc hx)).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with z hz
  exact (congrArg (globalBlowdown d) (c.left_inv hz)).symm

theorem globalBlowdownToShell_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalBlowdownToShell d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSpace_inclusion_immersion d)]
  exact ⟨globalBlowdownToShell_continuous d, globalBlowdown_smooth d⟩

/-- The old globally defined projector zero section remains an actual smooth map after gluing. -/
theorem globalExceptionalMap_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalMap d y) := by
  have he : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ exceptionalPoint :=
    localBlowup_model_forward_smooth.comp exceptionalPoint_isSmoothEmbedding.contMDiff
  have hl : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalLocal d y) := by
    apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
    exact he
  exact (globalLocalSiteInclusion_smooth d y).comp hl

end KnotHolonomy.Dots.Development.ImmersedCobordism
