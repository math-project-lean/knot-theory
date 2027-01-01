import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03ContinuousGeodesics
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
theorem geodesics_in_chart {m : ℕ} (g : MetricCoeff m) (z : Coord m × Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z.1)
    (hn : (g z.1).det ≠ 0) (U : Set (Coord m)) (hU : IsOpen U) (hz : z.1 ∈ U) :
    ∃ δ > 0, ∃ F : (Coord m × Coord m) × ℝ → Coord m × Coord m,
      ∀ x ∈ Metric.ball z δ, F (x,0) = x ∧
        ∀ t ∈ Ioo (-δ) δ, (F (x,t)).1 ∈ U ∧
          HasDerivAt (fun s => F (x,s)) (spray g (F (x,t))) t := by
  obtain ⟨r,hr,ε,he,F,hC,hF⟩ := continuous_geodesic_family g z hs hn
  have hA : ContinuousAt F (z,0) := hC.continuousAt <|
    prod_mem_nhds (Metric.closedBall_mem_nhds z hr) (Icc_mem_nhds (neg_lt_zero.mpr he) he)
  have hZ := (hF z (Metric.mem_closedBall_self hr.le)).1
  have hN : (fun p => (F p).1) ⁻¹' U ∈ 𝓝 (z,0) :=
    (continuous_fst.continuousAt.comp hA).preimage_mem_nhds (hU.mem_nhds (by simpa [hZ] using hz))
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hN
  let δ := min d (min r ε)
  have hd' : δ ≤ d := min_le_left _ _
  have hr' : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have he' : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min hd (lt_min hr he),F,?_⟩
  intro x hx
  have hx' := hF x (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans hr'))
  refine ⟨hx'.1,?_⟩
  intro t ht
  refine ⟨hD ?_, hx'.2 t ⟨lt_of_le_of_lt (neg_le_neg he') ht.1,ht.2.trans_le he'⟩⟩
  apply Metric.mem_ball.mpr
  rw [Prod.dist_eq]
  exact max_lt ((Metric.mem_ball.mp hx).trans_le hd') (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg hd') ht.1,ht.2.trans_le hd'⟩)
#print axioms geodesics_in_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
