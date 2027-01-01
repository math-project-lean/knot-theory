import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeOverlapDomain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

theorem compactConvexChartGerm (hconv : Convex ℝ (range I)) (hclosed : IsClosed (range I))
    (p : M) (z : E) (hz : z ∈ (extChartAt I p).target) :
    ∃ S : Set E, S ⊆ (extChartAt I p).target ∧ z ∈ S ∧
      IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧ S ∈ nhdsWithin z (extChartAt I p).target := by
  have hnear := extChartAt_target_mem_nhdsWithin_of_mem hz
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let R := ε/2
  have hR : 0 < R := by dsimp [R]; positivity
  let S := closedBall z R ∩ range I
  have hrange : z ∈ range I := extChartAt_target_subset_range p hz
  have hzS : z ∈ S := ⟨mem_closedBall_self hR.le,hrange⟩
  have hpart : S ⊆ (extChartAt I p).target := by
    intro w hw
    have hw' : w ∈ ball z ε := mem_ball.mpr ((mem_closedBall.mp hw.1).trans_lt (by dsimp [R]; linarith))
    first | exact hsmall ⟨hw',hw.2⟩ | exact hsmall ⟨hw.2,hw'⟩
  have hcompact : IsCompact S := (isCompact_closedBall z R).inter_right hclosed
  have hS : Convex ℝ S := (convex_closedBall z R).inter hconv
  have hint : (interior S).Nonempty := by
    have hzC := I.range_subset_closure_interior hrange
    obtain ⟨w,hw,hb⟩ := mem_closure_iff.mp hzC (ball z R) isOpen_ball (mem_ball_self hR)
    refine ⟨w,?_⟩
    apply interior_mono (show ball z R ∩ interior (range I) ⊆ S from
      fun _ hu => ⟨ball_subset_closedBall hu.1,interior_subset hu.2⟩)
    rw [(isOpen_ball.inter isOpen_interior).interior_eq]
    first | exact ⟨hw,hb⟩ | exact ⟨hb,hw⟩
  have huniq : UniqueDiffOn ℝ S := fun _ hw => uniqueDiffWithinAt_convex hS hint (subset_closure hw)
  have hnh : S ∈ nhdsWithin z (extChartAt I p).target := by
    have hB : closedBall z R ∈ nhdsWithin z (extChartAt I p).target :=
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hR)
    have hA : range I ∈ nhdsWithin z (extChartAt I p).target :=
      mem_of_superset self_mem_nhdsWithin (extChartAt_target_subset_range p)
    exact inter_mem hB hA
  exact ⟨S,hpart,hzS,hcompact,hS,huniq,hnh⟩

#print axioms compactConvexChartGerm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
