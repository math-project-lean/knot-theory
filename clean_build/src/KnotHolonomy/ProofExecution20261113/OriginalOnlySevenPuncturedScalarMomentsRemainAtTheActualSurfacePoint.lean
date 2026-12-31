import KnotHolonomy.ProofExecution20261113.OriginalTheFourWeakScalarRowsOnlyUseTestsOutsideTheActualAxis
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
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000


namespace KnotHolonomy.ProofExecution20261113.OriginalOnlySevenPuncturedScalarMomentsRemainAtTheActualSurfacePoint

universe u

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

theorem only_seven_punctured_scalar_moments_remain_at_the_actual_surface_point :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      ∀ ρ : Model 4 → ℝ, ContDiff ℝ ∞ ρ → 0 < ρ c →
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      ∀ X : Model 4 → Fin 4 → ℝ,
      let μ := (volume : Measure (Model 4)).restrict Ω
      (∀ i, MemLp (fun z => X z i) 2 μ) →
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      let d := fun (f : (Model 4) → ℝ) (j : Fin 4) (z : (Model 4)) => fderiv ℝ f z (b j)
      (∀ f : (Model 4) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∀ i j : Fin 4, (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
        (∫ z, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * d f j z) ∂μ) = 0) →
      ∃ a : ℝ, 0 < a ∧ a ≤ R ∧ ∃ H : (Model 4) → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (Metric.ball c a)) ∧
        H =ᵐ[(volume : Measure (Model 4)).restrict (Metric.ball c a)] X := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ hρ hpos μρ W hν hR hU gc g X μ hX b d hw
  have hc : ASDGeometry.normalProjection c = 0 :=
    (OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s).2.1
  obtain ⟨hD, _⟩ :=
    OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit
      S hG s R hν hR hU
  have hg : ContDiffOn ℝ ∞ g Ω := by
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro t
    let e := S4StereographicMetric.basis
    have he : (fun z => CovariantSobolev.metricGram gc z j t) = (fun z => gc.tensor z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e j))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e t))) := by
      funext z
      exact (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j t)
        (cover_gram_is_metric_gram gc z)).symm
    change ContDiffOn ℝ ∞ (fun z => CovariantSobolev.metricGram gc z j t) Ω
    rw [he]
    exact (original_cover_metric_pairing_smooth gc (e j) (e t)).contDiffOn
  have hp : ∀ z ∈ Ω, (g z).PosDef :=
    fun z _ => CFCMetricReadout.metricGram_posDef gc z
  refine OriginalTheFourWeakScalarRowsOnlyUseTestsOutsideTheActualAxis.the_four_weak_scalar_rows_only_use_tests_outside_the_actual_axis
    c hc R hR g ρ hg hp hρ.contDiffOn hpos X hX ?_
  intro f hf hfcomp hs
  apply hw f hf hfcomp
  intro z hz
  obtain ⟨hzΩ, hzoff⟩ := hs hz
  refine ⟨hzΩ, ?_⟩
  change D = U \ {z | ASDGeometry.normalProjection z = 0} at hD
  rw [hD]
  exact ⟨hU (Metric.ball_subset_closedBall hzΩ), hzoff⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      ∀ ρ : Model 4 → ℝ, ContDiff ℝ ∞ ρ → 0 < ρ c →
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      ∀ X : Model 4 → Fin 4 → ℝ,
      let μ := (volume : Measure (Model 4)).restrict Ω
      (∀ i, MemLp (fun z => X z i) 2 μ) →
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      let d := fun (f : (Model 4) → ℝ) (j : Fin 4) (z : (Model 4)) => fderiv ℝ f z (b j)
      (∀ f : (Model 4) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∀ i j : Fin 4, (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
        (∫ z, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * d f j z) ∂μ) = 0) →
      ∃ a : ℝ, 0 < a ∧ a ≤ R ∧ ∃ H : (Model 4) → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (Metric.ball c a)) ∧
        H =ᵐ[(volume : Measure (Model 4)).restrict (Metric.ball c a)] X := only_seven_punctured_scalar_moments_remain_at_the_actual_surface_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlySevenPuncturedScalarMomentsRemainAtTheActualSurfacePoint
