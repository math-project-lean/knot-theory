import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02MeshMeasurable
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

private theorem ae_open_unitInterval : ∀ᵐt:ℝ ∂volume.restrict (Icc (0:ℝ) 1),t∈Ioo (0:ℝ) 1 := by
  have hzero : ∀ᵐt:ℝ ∂volume,t≠0 := by simp [ae_iff]
  have hone : ∀ᵐt:ℝ ∂volume,t≠1 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hzero,ae_restrict_of_ae hone] with t ht h0 h1
  exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩

/-- The actual uniform finite affine interpolants of any C1 curve have
convergent integral lengths for its SAME positive smooth local metric.
Only local tangent-quadratic continuity is needed; no global metric extension,
no supplied polygon approximation and no supplied length bound are assumed. -/
theorem actualCurve_polygonMetricLength_tendsto (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (f v : ℝ→Model 4) (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hfball : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r) :
    Tendsto (fun n=>coordinateMetricLength g (actualMeshPosition f n)
      (fun t=>actualChordVelocity f (meshLeft n t) (meshRight n t))) atTop
      (𝓝 (coordinateMetricLength g f v)) := by
  obtain ⟨C0,hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  let C : ℝ := |C0|+1
  have hC : 0<C := by dsimp [C]; positivity
  have hvC : ∀t∈Icc (0:ℝ) 1,‖v t‖≤C := by
    intro t ht
    exact (hC0 t ht).trans (by dsimp [C]; linarith [le_abs_self C0])
  have hnC : ∀n,∀t∈Ico (0:ℝ) 1,‖actualChordVelocity f (meshLeft n t) (meshRight n t)‖≤C := by
    intro n t ht
    obtain ⟨ha0,hat,htb,hb1⟩ := actualMesh_bounds n t ht
    have h := actualChordVelocity_error f v 0 _ _ C (lt_of_le_of_lt hat htb)
      (fun s hs=>hf s ⟨le_trans ha0 hs.1,le_trans hs.2 hb1⟩)
      (fun s hs=>by simpa only [sub_zero] using hvC s ⟨le_trans ha0 hs.1,le_trans hs.2 hb1⟩)
    simpa only [sub_zero] using h
  let K : Set (Model 4×Model 4) := Metric.closedBall c r ×ˢ Metric.closedBall (0:Model 4) C
  have hK : IsCompact K := (isCompact_closedBall c r).prod (isCompact_closedBall (0:Model 4) C)
  have hgK : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2) K := hg.mono (fun z hz=>⟨hz.1,mem_univ _⟩)
  have hs : ContinuousOn (coordinateMetricSpeed g) K := Real.continuous_sqrt.comp_continuousOn hgK
  have hnK : ∀n,∀t∈Ico (0:ℝ) 1,
      (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t))∈K := by
    intro n t ht
    constructor
    · exact Metric.mem_closedBall.mpr (actualMeshPosition_mem_ball f c r hfball n t ht).le
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hnC n t ht
  have hfK : ∀t∈Icc (0:ℝ) 1,(f t,v t)∈K := by
    intro t ht
    constructor
    · exact Metric.mem_closedBall.mpr (hfball t ht).le
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hvC t ht
  obtain ⟨M,hM,hMb⟩ := compactSpeedExtension_bound g K hK hgK
  have hD : Tendsto (fun n=>∫t in Icc (0:ℝ) 1,
      compactSpeedExtension g K (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t))) atTop
      (𝓝 (coordinateMetricLength g f v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ=>M)
    · exact Eventually.of_forall (fun n=>((compactSpeedExtension_measurable g K hK hgK).comp
        ((actualMesh_position_measurable f n).prodMk (actualMesh_velocity_measurable f n))).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n=>Eventually.of_forall (fun t=>hMb _))
    · exact integrable_const M
    · filter_upwards [ae_open_unitInterval] with t ht
      have htc : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
      have hto : t∈Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
      have hvc : ContinuousAt v t := (hv t htc).continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hpair := (actualMeshPosition_tendsto f v hf t hvc hto).prodMk_nhds
        (actualUniformMesh_chordVelocity_tendsto f v hf t hvc hto)
      have hsl : Tendsto (fun n=>coordinateMetricSpeed g
          (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t))) atTop
          (𝓝 (coordinateMetricSpeed g (f t,v t))) :=
        (hs (f t,v t) (hfK t htc)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hpair,Eventually.of_forall (fun n=>hnK n t hto)⟩)
      exact hsl.congr' (Eventually.of_forall (fun n=>(compactSpeedExtension_on g K _ (hnK n t hto)).symm))
  have heq (n : ℕ) : (∫t in Icc (0:ℝ) 1,
      compactSpeedExtension g K (actualMeshPosition f n t,actualChordVelocity f (meshLeft n t) (meshRight n t))) =
      coordinateMetricLength g (actualMeshPosition f n) (fun t=>actualChordVelocity f (meshLeft n t) (meshRight n t)) := by
    apply integral_congr_ae
    filter_upwards [ae_open_unitInterval] with t ht
    exact compactSpeedExtension_on g K _ (hnK n t ⟨ht.1.le,ht.2⟩)
  simpa only [heq] using hD
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualCurve_polygonMetricLength_tendsto
