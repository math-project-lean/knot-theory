import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter
open scoped Topology ContDiff

namespace Knot036.Chart

theorem compact_inverse_smooth {X E V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U K : Set X} (huo : IsOpen U) (hc : IsCompact K) (hu : K ⊆ U)
    {v : X → E} (hv : ContDiff ℝ ∞ v) (hs : ∀ z ∉ K, v z = 0)
    {L : X → E →L[ℝ] V} (hL : ContDiffOn ℝ ∞ L U) :
    ContDiff ℝ ∞ (fun z => L z (v z)) ∧ ∀ z ∉ K, L z (v z) = 0 := by
  have hZero (z : X) (hz : z ∉ K) : L z (v z) = 0 :=
    (congrArg (fun y => L z y) (hs z hz)).trans (L z).map_zero
  refine ⟨?_, hZero⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact (hL.clm_apply hv.contDiffOn).contDiffAt (huo.mem_nhds hz)
  · have hzK : z ∉ K := fun hzK => hz (hu hzK)
    have hGerm : (fun y => L y (v y)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (show z ∈ Kᶜ from hzK)] with y hy
      exact hZero y hy
    exact contDiffAt_const.congr_of_eventuallyEq hGerm

end Knot036.Chart
