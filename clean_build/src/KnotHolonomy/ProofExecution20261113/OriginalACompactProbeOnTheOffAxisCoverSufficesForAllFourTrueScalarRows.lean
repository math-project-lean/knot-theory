import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheDivergenceOfTheChosenScalarLiftRemainsOnThePuncturedBall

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
open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactProbeOnTheOffAxisCoverSufficesForAllFourTrueScalarRows

universe u

theorem a_compact_probe_on_the_off_axis_cover_suffices_for_all_four_true_scalar_rows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let chart := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    ∀ (hG : S.GeometryConditions) (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
    Integrable F S.measure →
    (∀ (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let X := fun (x : E) (i : Fin 4) => a x (b i);
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let Ω := Metric.ball c R;
      0 < R → Metric.closedBall c R ⊆ U →
      ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ 0 < ρ c ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∫ z in Ω, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * fderiv ℝ f z (b j))) = 0) →
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball c r₁
      Metric.closedBall c r₁ ⊆ U ∧
      ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
        (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
          H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
  intro Knot disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro chart α hα hLoc hν hG β heq F hF hdiv s C D φ j E c U
  have ht : Completion.surfaceMap disk s ∈ C.chart.target := by
    change Completion.surfaceMap disk s ∈ (S.atlas.charts s).chart.chart.target
    rw [hG.atlasReduction.1 s]
    exact hG.metric.2.1.1 s
  have hc : c ∈ C.chart.source := C.chart.map_target ht
  have hz : ASDGeometry.normalProjection c = 0 :=
    (OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s).2.1
  have hsum : ASDGeometry.tangentialProjection c +
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection c) = c := by
    ext q
    fin_cases q <;> simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
      ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hzero : NormalCone.coverMap ν 0 = 0 := by simp [NormalCone.coverMap]
  have hfix : ASDGeometry.normalUniformizingCoordinates ν c = c := by
    rw [ASDGeometry.normalUniformizingCoordinates, hz, hzero]
    rwa [hz] at hsum
  have hcU : c ∈ U := by
    change ASDGeometry.normalUniformizingCoordinates ν c ∈ C.chart.source
    rwa [hfix]
  have hopen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  obtain ⟨R, hR, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hcU)
  exact OriginalOnlyTheDivergenceOfTheChosenScalarLiftRemainsOnThePuncturedBall.only_the_divergence_of_the_chosen_scalar_lift_remains_on_the_punctured_ball
    S α hα hLoc hν hG β heq hF s R hR hU (hdiv s R hR hU)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let chart := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    ∀ (hG : S.GeometryConditions) (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
    Integrable F S.measure →
    (∀ (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let X := fun (x : E) (i : Fin 4) => a x (b i);
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let Ω := Metric.ball c R;
      0 < R → Metric.closedBall c R ⊆ U →
      ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ 0 < ρ c ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
        (∫ z in Ω, ρ z * (∑ j, ∑ i, (g z)⁻¹ j i * X z i * fderiv ℝ f z (b j))) = 0) →
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball c r₁
      Metric.closedBall c r₁ ⊆ U ∧
      ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
        (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
          H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i))) := a_compact_probe_on_the_off_axis_cover_suffices_for_all_four_true_scalar_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalACompactProbeOnTheOffAxisCoverSufficesForAllFourTrueScalarRows
