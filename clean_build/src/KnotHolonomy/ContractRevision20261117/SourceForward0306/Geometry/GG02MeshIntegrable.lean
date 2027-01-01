import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02MeshCells
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-- Local compact metric control proves integrability of the actual interpolant;
no global extension of the metric or derivative of a zero extension is used. -/
theorem actualMesh_speed_integrable (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (f v : ℝ→Model 4) (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hfball : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r)
    (n : ℕ) : IntegrableOn (fun t=>coordinateMetricSpeed g
      (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t))) (Icc (0:ℝ) 1) := by
  obtain ⟨C,hC,hbound⟩ := actualMeshVelocity_uniform_bound f v hf hv
  let K : Set (Model 4×Model 4) := Metric.closedBall c r ×ˢ Metric.closedBall (0:Model 4) C
  have hK : IsCompact K := (isCompact_closedBall c r).prod (isCompact_closedBall (0:Model 4) C)
  have hgK : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2) K := hg.mono (fun z hz=>⟨hz.1,mem_univ _⟩)
  have hone : ∀ᵐt:ℝ ∂volume,t≠1 := by simp [ae_iff]
  have hin : ∀ᵐt:ℝ ∂volume.restrict (Icc (0:ℝ) 1),
      (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t))∈K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hone] with t ht ht1
    have hto : t∈Ico (0:ℝ) 1 := ⟨ht.1,lt_of_le_of_ne ht.2 ht1⟩
    exact ⟨Metric.mem_closedBall.mpr (actualMeshPosition_mem_ball f c r hfball n t hto).le,
      by simpa only [Metric.mem_closedBall,dist_zero_right] using hbound n t hto⟩
  obtain ⟨M,hM,hMb⟩ := compactSpeedExtension_bound g K hK hgK
  have hext : Integrable (fun t=>compactSpeedExtension g K
      (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t)))
      (volume.restrict (Icc (0:ℝ) 1)) :=
    (integrable_const M).mono'
      (((compactSpeedExtension_measurable g K hK hgK).comp
        ((actualMesh_position_measurable f n).prodMk (actualMesh_velocity_measurable f n))).aestronglyMeasurable)
      (Eventually.of_forall (fun t=>hMb _))
  apply hext.congr
  filter_upwards [hin] with t ht
  exact compactSpeedExtension_on g K _ ht

/-- Actual adjacent cell integrals give the literal finite polygon length sum. -/
theorem actualMesh_length_finite_sum (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (f v : ℝ→Model 4) (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hfball : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r)
    (n : ℕ) :
    (∑k∈Finset.range (n+1),segmentMetricLength g (f (meshNode n k)) (f (meshNode n (k+1)))) =
      coordinateMetricLength g (actualMeshPosition f n)
        (fun t=>actualChordVelocity f (meshLeft n t) (meshRight n t)) := by
  have hint := actualMesh_speed_integrable g c r hg f v hf hv hfball n
  have hc : ∀k<n+1, IntervalIntegrable (fun t=>coordinateMetricSpeed g
      (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t))) volume
      (meshNode n k) (meshNode n (k+1)) := by
    intro k hk
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (actualMeshNode_strict n k).le).mpr
    apply hint.mono_set
    intro t ht
    exact ⟨le_trans (actualMeshNode_mem n k (by omega)).1 ht.1,
      le_trans ht.2 (actualMeshNode_mem n (k+1) (by omega)).2⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hc
  simp only [actualMesh_cell_length,actualMeshNode_zero,actualMeshNode_terminal] at hsum
  rw [coordinateMetricLength,integral_Icc_eq_integral_Ioc]
  simpa only [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)] using hsum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMesh_speed_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMesh_length_finite_sum
