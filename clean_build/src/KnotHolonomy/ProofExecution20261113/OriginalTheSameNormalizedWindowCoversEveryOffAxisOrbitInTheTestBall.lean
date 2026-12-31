import KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.ProofExecution20261113
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameNormalizedWindowCoversEveryOffAxisOrbitInTheTestBall

universe u

theorem the_same_normalized_window_covers_every_off_axis_orbit_in_the_test_ball :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        (∀ z : D, z.val ∈ Ω → ASDAdjoint.coverPoint ν C z ∈ W) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Γ),
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          (∀ z w : D, ASDAdjoint.coverPoint ν C z = ASDAdjoint.coverPoint ν C w ↔
            ∃ δ, O δ z.val = w.val) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU
  obtain ⟨hD,hρ,hpos,hW,hflat,q,hq,hpush,hpoint,Γ,hfin,hmul,hpres,hball,hstable,horbit⟩ :=
    OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit
      S hG s R hν hR hU
  refine ⟨hD,hρ,hpos,hW,hflat,q,hq,hpush,hpoint,?_,Γ,hfin,hmul,hpres,hball,hstable,horbit,?_⟩
  · intro z hz
    have hc : ASDGeometry.normalProjection c = 0 :=
      (OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
        S s).2.1
    let F := ASDGeometry.normalUniformizingCoordinates ν
    have hradius : ∀ y, dist (F y) c = dist y c :=
      (OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure.the_original_axis_centered_windows_keep_their_actual_physical_cover_measure
        S hG s c hc).1
    have hsrc : F z.val ∈ C.chart.source := z.property.1
    change C.chart (F z.val) ∈ C.chart.target ∧
      dist (C.chart.symm (C.chart (F z.val))) c < R
    refine ⟨C.chart.map_source hsrc,?_⟩
    rw [C.chart.left_inv hsrc, hradius z.val]
    exact Metric.mem_ball.mp hz
  · intro z w
    have h := horbit z.val z.property w.val w.property
    rw [hpoint z.val z.property, hpoint w.val w.property] at h
    exact h

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ y, ∀ hy : y ∈ D, q y = ASDAdjoint.coverPoint ν C ⟨y,hy⟩) ∧
        (∀ z : D, z.val ∈ Ω → ASDAdjoint.coverPoint ν C z ∈ W) ∧
        ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Γ),
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
          (∀ δ, MeasurePreserving (O δ) volume volume) ∧
          (∀ δ, O δ '' Ω = Ω) ∧
          (∀ δ, MapsTo (O δ) D D) ∧
          (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          (∀ z w : D, ASDAdjoint.coverPoint ν C z = ASDAdjoint.coverPoint ν C w ↔
            ∃ δ, O δ z.val = w.val) := the_same_normalized_window_covers_every_off_axis_orbit_in_the_test_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameNormalizedWindowCoversEveryOffAxisOrbitInTheTestBall
