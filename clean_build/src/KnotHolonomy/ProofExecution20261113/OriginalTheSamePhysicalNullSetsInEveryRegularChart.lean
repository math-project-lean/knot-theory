import KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalNullSetsInEveryRegularChart

universe u

/- The predicates used below can involve an arbitrary physical representative.
   We use both pushforwards so that neither predicate needs to be measurable. -/
private theorem inverse_restriction
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (D : Measure (Model 4))
    (hs : MeasurableSet c.source)
    (hc : AEMeasurable c (μ.restrict c.source))
    (hi : AEMeasurable c.symm D)
    (hf : Measure.map c (μ.restrict c.source) = D) :
    Measure.map c.symm D = μ.restrict c.source := by
  have hi' : AEMeasurable c.symm (Measure.map c (μ.restrict c.source)) := by
    rw [hf]
    exact hi
  have hid : c.symm ∘ c =ᵐ[μ.restrict c.source] id := by
    filter_upwards [ae_restrict_mem (μ := μ) hs] with q hq
    exact c.left_inv hq
  calc
    Measure.map c.symm D =
        Measure.map c.symm (Measure.map c (μ.restrict c.source)) := by rw [hf]
    _ = Measure.map (c.symm ∘ c) (μ.restrict c.source) :=
      AEMeasurable.map_map_of_aemeasurable hi' hc
    _ = Measure.map id (μ.restrict c.source) := Measure.map_congr hid
    _ = μ.restrict c.source := Measure.map_id

/- The density need only be positive and continuous on the target.
   Its extension beyond the target is immaterial. -/
private theorem forget_weight
    {U : Set (Model 4)} (hU : MeasurableSet U)
    (ρ : Model 4 → ℝ) (hρ : ContinuousOn ρ U)
    (hpos : ∀ w ∈ U, 0 < ρ w) (J : Model 4 → Prop) :
    (∀ᵐ w ∂((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (ρ z))).restrict U, J w) ↔
    ∀ᵐ w ∂volume.restrict U, J w := by
  let d := fun w => ENNReal.ofReal (ρ w)
  have hm : AEMeasurable ρ (volume.restrict U) := hρ.aemeasurable hU
  have hd : AEMeasurable d (volume.restrict U) := hm.ennreal_ofReal
  rw [restrict_withDensity hU]
  refine (ae_withDensity_iff' (p := J) hd).trans ?_
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem (μ := volume) hU] with w hw hwU
    exact hw (ne_of_gt (ENNReal.ofReal_pos.mpr (hpos w hwU)))
  · intro h
    filter_upwards [h] with w hw
    exact fun _ => hw

private theorem transport_predicates
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet c.source) (ht : MeasurableSet c.target)
    (hc : ContinuousOn c c.source) (hi : ContinuousOn c.symm c.target)
    (hρ : ContinuousOn ρ c.target) (hpos : ∀ w ∈ c.target, 0 < ρ w)
    (hf : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target) :
    (∀ J : P → Prop,
      (∀ᵐ q ∂μ.restrict c.source, J q) ↔
        ∀ᵐ w ∂volume.restrict c.target, J (c.symm w)) ∧
    (∀ J : Model 4 → Prop,
      (∀ᵐ w ∂volume.restrict c.target, J w) ↔
        ∀ᵐ q ∂μ.restrict c.source, J (c q)) := by
  let D := ((volume : Measure (Model 4)).withDensity
    (fun w => ENNReal.ofReal (ρ w))).restrict c.target
  have hm : AEMeasurable c (μ.restrict c.source) := hc.aemeasurable hs
  have hn : AEMeasurable c.symm D := hi.aemeasurable ht
  have hr := inverse_restriction μ c D hs hm hn hf
  have toChart (J : P → Prop) (h : ∀ᵐ q ∂μ.restrict c.source, J q) :
      ∀ᵐ w ∂volume.restrict c.target, J (c.symm w) := by
    have h' : ∀ᵐ q ∂Measure.map c.symm D, J q := by
      rw [hr]
      exact h
    exact (forget_weight ht ρ hρ hpos (fun w => J (c.symm w))).mp
      (ae_of_ae_map hn h')
  have toSource (J : Model 4 → Prop) (h : ∀ᵐ w ∂volume.restrict c.target, J w) :
      ∀ᵐ q ∂μ.restrict c.source, J (c q) := by
    have h' : ∀ᵐ w ∂Measure.map c (μ.restrict c.source), J w := by
      rw [hf]
      exact (forget_weight ht ρ hρ hpos J).mpr h
    exact ae_of_ae_map hm h'
  constructor
  · intro J
    refine ⟨toChart J, ?_⟩
    intro h
    have h' := toSource (fun w => J (c.symm w)) h
    filter_upwards [h', ae_restrict_mem (μ := μ) hs] with q hq hqs
    change J (c.symm (c q)) at hq
    rwa [c.left_inv hqs] at hq
  · intro J
    refine ⟨toSource J, ?_⟩
    intro h
    have h' := toChart (fun q => J (c q)) h
    filter_upwards [h', ae_restrict_mem (μ := volume) ht] with w hw hwt
    change J (c (c.symm w)) at hw
    rwa [c.right_inv hwt] at hw

theorem the_same_physical_null_sets_in_every_regular_chart :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    (∀ w ∈ c.target, 0 < ρ w) ∧
    (∀ J : P → Prop,
      (∀ᵐ q ∂μ.restrict c.source, J q) ↔
        ∀ᵐ w ∂volume.restrict c.target, J (c.symm w)) ∧
    (∀ J : Model 4 → Prop,
      (∀ᵐ w ∂volume.restrict c.target, J w) ↔
        ∀ᵐ q ∂μ.restrict c.source, J (c q)) := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ hS hFrames p c ρ
  have hpos : ∀ w ∈ c.target, 0 < ρ w := by
    intro w hw
    obtain ⟨r, hr, _, _, _, _, _b, _B, hb, _, hbounds, _⟩ :=
      OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments.the_same_regular_density_returns_both_integrable_physical_moments
        S hS hFrames p w hw
    exact hb.trans_le (hbounds w (Metric.mem_closedBall_self hr.le)).1
  have hs : MeasurableSet c.source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).measurableSet
  have ht : MeasurableSet c.target :=
    (isOpen_extChartAt_target (I := 𝓡 4) p).measurableSet
  have hc : ContinuousOn c c.source := continuousOn_extChartAt (I := 𝓡 4) p
  have hi : ContinuousOn c.symm c.target := continuousOn_extChartAt_symm (I := 𝓡 4) p
  have hρ : ContinuousOn ρ c.target :=
    (AdjointCoordinateDensity.density_contDiffOn (G := G) g p).continuousOn
  exact ⟨hpos, transport_predicates μ c ρ hs ht hc hi hρ hpos (hS.volume p)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    (∀ w ∈ c.target, 0 < ρ w) ∧
    (∀ J : P → Prop,
      (∀ᵐ q ∂μ.restrict c.source, J q) ↔
        ∀ᵐ w ∂volume.restrict c.target, J (c.symm w)) ∧
    (∀ J : Model 4 → Prop,
      (∀ᵐ w ∂volume.restrict c.target, J w) ↔
        ∀ᵐ q ∂μ.restrict c.source, J (c q)) := the_same_physical_null_sets_in_every_regular_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalNullSetsInEveryRegularChart
