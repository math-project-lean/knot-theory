import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceBoundary
import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedCounts

/-!
# Assembled actual disk-puncturing theorem

All existence and preservation clauses below are proved from the supplied disk.
The theorem does not assume a cobordism or conclude an instanton cost inequality.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000

namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Every supplied disk admits an actual clean puncture, with an embedded smooth inner
circle, ambient single-sheet isolation, unchanged signed counts, and a surviving
literal collar of its original knot. No additional geometric input is required. -/
theorem exists_actual_puncture (d : ImmersedDisk K) :
    ∃ p ∈ interiorD2, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall p r ⊆ interiorD2 ∧
      Topology.IsClosedEmbedding (fun q : Metric.closedBall p r => d.map q) ∧
      Topology.IsClosedEmbedding (innerEnd d p r) ∧
      IsImmersion (𝓡 1) 𝓘(ℝ, E4) ∞ (innerEnd d p r) ∧
      (puncturedPositiveDoubleImages d p r).ncard = positiveDoublePointCount d ∧
      (puncturedNegativeDoubleImages d p r).ncard = negativeDoublePointCount d ∧
      (puncturedDoubleImages d p r).ncard = totalDoublePointCount d ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ closedD2,
        d.map q ∈ Metric.ball (d.map p) ε → q ∈ Metric.ball p r) ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ d.collarWidth ∧
        ∀ t ∈ Icc (1 - δ) 1, ∀ z : Circle,
          t • circlePoint z ∈ puncturedDomain p r ∧
          d.map (t • circlePoint z) = t • ambientKnot K z) := by
  obtain ⟨p, hp, r, hr, hmargin, hsub, hi, hclean⟩ := exists_clean_patch_with_margin d
  have hsingle : d.map p ∉ doubleImages d.map :=
    hclean p (Metric.mem_closedBall_self hr.le)
  exact ⟨p, hp, r, hr, hsub, closedBall_isClosedEmbedding d hi,
    innerEnd_isClosedEmbedding d hr hi, innerEnd_isImmersion d hr hsub,
    punctured_positive_count_eq d hclean, punctured_negative_count_eq d hclean,
    punctured_total_count_eq d hclean,
    exists_ambient_isolation d hp hsingle Metric.isOpen_ball (Metric.mem_ball_self hr),
    exists_surviving_outer_collar d hmargin⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
