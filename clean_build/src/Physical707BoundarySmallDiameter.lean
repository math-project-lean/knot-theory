import Physical707BoundaryIntrinsicUpperBound
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem boundaryPhysicalSmallDiameter
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (p : M) (eps : ℝ) (he : 0<eps) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧
      ∀ a∈U,∀ b∈U,ambientIntrinsic I G univ a b<ENNReal.ofReal eps := by
  let e := extChartAt I p
  let c := e p
  obtain ⟨r,hr,hc,cv,sub⟩ := actualBoundaryModelNeighborhood I p
  let C := Metric.closedBall c r ∩ range I
  have ud : UniqueMDiffOn 𝓘(ℝ,E) e.target :=
    uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_extChartAt_target p)
  obtain ⟨K,hk,h⟩ := boundaryConvexCompactIntrinsicUpperBound I G cg e
    (contMDiffOn_extChartAt_symm p) ud C hc cv sub
  let delta := min r (eps/(4*K))
  have hd : 0<delta := lt_min hr (by positivity)
  have smallr : delta≤r := min_le_left _ _
  have smallk : delta≤eps/(4*K) := min_le_right _ _
  let U := e.source ∩ e ⁻¹' Metric.ball c delta
  have ou : IsOpen U := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  have pu : p∈U := ⟨mem_extChartAt_source p,Metric.mem_ball_self hd⟩
  have inc (q : M) (hq : q∈U) : e q∈C := by
    refine ⟨Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hq.2).le.trans smallr),?_⟩
    have ht := e.map_source hq.1
    change extChartAt I p q∈(extChartAt I p).target at ht
    rw [extChartAt_target] at ht
    exact ht.2
  refine ⟨U,ou,pu,?_⟩
  intro a ha b hb
  have hu : dist (e a) c<delta := Metric.mem_ball.mp ha.2
  have hv : dist (e b) c<delta := Metric.mem_ball.mp hb.2
  have bound : ‖e b-e a‖<2*delta := by
    have ht := dist_triangle (e b) c (e a)
    rw [dist_comm c (e a)] at ht
    rw [←dist_eq_norm]
    linarith
  have four : 4*K*delta≤eps := by
    have hh := (le_div_iff₀ (by positivity : 0<4*K)).mp smallk
    nlinarith only [hh]
  have kb : K*‖e b-e a‖<eps := by
    nlinarith only [mul_lt_mul_of_pos_left bound hk,four,mul_pos hk hd]
  have result := (h (e a) (inc a ha) (e b) (inc b hb)).2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff he).mpr kb)
  rwa [e.left_inv ha.1,e.left_inv hb.1] at result
#print axioms boundaryPhysicalSmallDiameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
