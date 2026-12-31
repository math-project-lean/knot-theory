import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalSectionRegularity

/-! # Smooth comparison with the unchanged local blow-up atlas

Both directions are proved using the actual pre-existing charts and the genuine
generated bundle atlas. The homeomorphism alone is not used as smoothness evidence.
-/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem tautologicalTotalHomeomorph_smooth :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ tautologicalTotalHomeomorph := by
  intro x
  have hp := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓘(ℝ, ℂ)) (n := ∞) (fun s : BlowupSphere => tautologicalFiber s)
  rcases tautologicalTrivializations_cover x.proj with hn | hs
  · have hl := ((contMDiffOn_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas).contMDiffAt
      (northSphereChart.open_source.mem_nhds hn)).comp x (hp x)
    have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.comp tautologicalTotal_vector_smooth
    apply (northBlowupFrom_smooth.contMDiffAt.comp x (hl.prodMk_space (hf x))).congr_of_eventuallyEq
    filter_upwards [((tautologicalTrivialization false).open_source.mem_nhds
      (show x ∈ (tautologicalTrivialization false).source from hn))] with q hq
    exact (northBlowupFrom_to (tautologicalTotalHomeomorph q) hq).symm
  · have hl := ((contMDiffOn_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas).contMDiffAt
      (southSphereChart.open_source.mem_nhds hs)).comp x (hp x)
    have hf := (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.comp tautologicalTotal_vector_smooth
    apply (southBlowupFrom_smooth.contMDiffAt.comp x (hl.prodMk_space (hf x))).congr_of_eventuallyEq
    filter_upwards [((tautologicalTrivialization true).open_source.mem_nhds
      (show x ∈ (tautologicalTrivialization true).source from hs))] with q hq
    exact (southBlowupFrom_to (tautologicalTotalHomeomorph q) hq).symm

theorem localBlowupSphere_smooth :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ localBlowupSphere := by
  intro x
  rcases localBlowupCharts_cover x with hn | hs
  · have hc := (contMDiffOn_of_mem_maximalAtlas northBlowupChart_mem_maximalAtlas).contMDiffAt
      (northBlowupChart.open_source.mem_nhds hn)
    have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp x hc
    apply (northSphere_smooth.contMDiffAt.comp x hf).congr_of_eventuallyEq
    filter_upwards [northBlowupChart.open_source.mem_nhds hn] with q hq
    exact (congrArg localBlowupSphere (northBlowupFrom_to q hq)).symm
  · have hc := (contMDiffOn_of_mem_maximalAtlas southBlowupChart_mem_maximalAtlas).contMDiffAt
      (southBlowupChart.open_source.mem_nhds hs)
    have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp x hc
    apply (southSphere_smooth.contMDiffAt.comp x hf).congr_of_eventuallyEq
    filter_upwards [southBlowupChart.open_source.mem_nhds hs] with q hq
    exact (congrArg localBlowupSphere (southBlowupFrom_to q hq)).symm

theorem tautologicalTotalHomeomorph_inverse_smooth :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ tautologicalTotalHomeomorph.symm := by
  intro x
  rcases localBlowupCharts_cover x with hn | hs
  · apply ((tautologicalTrivialization false).contMDiffAt_iff
      (show tautologicalTotalHomeomorph.symm x ∈ (tautologicalTrivialization false).source from hn)).mpr
    refine ⟨localBlowupSphere_smooth x, ?_⟩
    exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.comp localBlowdown_smooth) x
  · apply ((tautologicalTrivialization true).contMDiffAt_iff
      (show tautologicalTotalHomeomorph.symm x ∈ (tautologicalTrivialization true).source from hs)).mpr
    refine ⟨localBlowupSphere_smooth x, ?_⟩
    exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.comp localBlowdown_smooth) x

def tautologicalTotalDiffeomorph :
    Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) TautologicalTotal LocalBlowup ∞ where
  toEquiv := tautologicalTotalHomeomorph.toEquiv
  contMDiff_toFun := tautologicalTotalHomeomorph_smooth
  contMDiff_invFun := tautologicalTotalHomeomorph_inverse_smooth

end KnotHolonomy.Dots.Development.ImmersedCobordism
