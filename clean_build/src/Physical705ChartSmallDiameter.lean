import Physical705ChartIntrinsicUpperBound
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem chartInteriorSmallIntrinsicDiameter
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (C : Set E) (hc : IsCompact C) (cv : Convex ℝ C) (sub : C⊆e.target)
    (c : E) (hc0 : c∈interior C) (eps : ℝ) (he : 0<eps) :
    ∃ delta : ℝ,0<delta ∧ Metric.ball c delta⊆C ∧
      ∀ u∈Metric.ball c delta,∀ v∈Metric.ball c delta,
      ambientIntrinsic I G univ (e.symm u) (e.symm v) < ENNReal.ofReal eps := by
  obtain ⟨K,hk,h⟩ := chartConvexCompactIntrinsicUpperBound I G cg e hi C hc cv sub
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc0)
  let delta := min r (eps/(4*K))
  have hd : 0<delta := lt_min hr (by positivity)
  have smallr : delta≤r := min_le_left _ _
  have smallk : delta≤eps/(4*K) := min_le_right _ _
  have ballsub : Metric.ball c delta ⊆ C := (Metric.ball_subset_ball smallr).trans br
  refine ⟨delta,hd,ballsub,?_⟩
  intro u hu v hv
  have hu' : dist u c<delta := Metric.mem_ball.mp hu
  have hv' : dist v c<delta := Metric.mem_ball.mp hv
  have bound : ‖v-u‖<2*delta := by
    have ht := dist_triangle v c u
    rw [dist_comm c u] at ht
    rw [←dist_eq_norm]
    linarith
  have four : 4*K*delta≤eps := by
    have hh := (le_div_iff₀ (by positivity : 0<4*K)).mp smallk
    nlinarith only [hh]
  have kb : K*‖v-u‖<eps := by
    nlinarith only [mul_lt_mul_of_pos_left bound hk,four,mul_pos hk hd]
  exact (h u (ballsub hu) v (ballsub hv)).2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff he).mpr kb)

theorem chartTargetSmallIntrinsicDiameter
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (c : E) (hc : c∈e.target) (eps : ℝ) (he : 0<eps) :
    ∃ delta : ℝ,0<delta ∧ Metric.ball c delta⊆e.target ∧
      ∀ u∈Metric.ball c delta,∀ v∈Metric.ball c delta,
      ambientIntrinsic I G univ (e.symm u) (e.symm v) < ENNReal.ofReal eps := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hc)
  let C := Metric.closedBall c (r/2)
  have hcpt : IsCompact C := isCompact_closedBall c (r/2)
  have cv : Convex ℝ C := convex_closedBall c (r/2)
  have cs : C⊆e.target := by
    intro q hq
    apply sub
    have hdist : dist q c≤r/2 := Metric.mem_closedBall.mp hq
    exact Metric.mem_ball.mpr (by linarith)
  have ci : c∈interior C := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Metric.ball_mem_nhds c (by positivity : 0<r/2)) Metric.ball_subset_closedBall
  obtain ⟨delta,hd,ds,h⟩ := chartInteriorSmallIntrinsicDiameter I G cg e hi C hcpt cv cs c ci eps he
  exact ⟨delta,hd,ds.trans cs,h⟩
#print axioms chartTargetSmallIntrinsicDiameter
#print axioms chartInteriorSmallIntrinsicDiameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
