import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
import KnotHolonomy.ProofExecution20261113.AdjointGeometryConstruction
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.FullContracts20261013.ASDReference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalCanonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields

universe u

set_option maxHeartbeats 5000000 in
private theorem metricVolumeDeterminesKappa :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (D : ASDGeometry.MetricData G) (A : ASDConfiguration.SmoothSU2Connection E),
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    μ = Classical.choose (ASDMetricVolumeConstruction.volumeGoal (G := G) D.metric) ∧
    ASDGeometry.MetricVolumeCondition G D.metric μ ∧
    (∀ a : ASDGeometry.Complement G,
      MeasureTheory.Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict (extChartAt (𝓡 4) a).source) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G D.metric a z).det))).restrict
          (extChartAt (𝓡 4) a).target) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' ↔ μ' = μ) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' →
      (ASDConfiguration.KappaIntegrable E D.metric μ' A ↔
        ASDConfiguration.KappaIntegrable E D.metric μ A) ∧
      ASDConfiguration.kappa E D.metric μ' A = ASDConfiguration.kappa E D.metric μ A) := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro D A μ
  have hμ : ASDGeometry.MetricVolumeCondition G D.metric μ :=
    ASDMetricVolumeConstruction.metricVolume_spec (G := G) D.metric
  have huniq : ∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' ↔ μ' = μ := by
    intro μ'
    constructor
    · intro hμ'
      exact ASDMetricVolumeConstruction.metricVolume_unique (G := G) D.metric μ' μ hμ' hμ
    · intro he
      exact he.symm ▸ hμ
  refine ⟨ASDMetricVolumeConstruction.metricVolume_full_value (G := G) D.metric,
    hμ, hμ, huniq, ?_⟩
  intro μ' hμ'
  have he := (huniq μ').mp hμ'
  subst μ'
  exact ⟨Iff.rfl, rfl⟩

set_option maxHeartbeats 9000000 in
private theorem derivativeOnOriginalSections :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (J : ASDAdjoint.Geometry E)
      (Dref : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E A.val.val T σ q v ∧
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val σ q v) ∧
        A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val σ q v)) := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro A J Dref
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  refine ⟨Dref.property.1, ?_⟩
  intro T σ hT hσ q v
  have h := Dref.property.2 T σ hT hσ q v
  have hsub :
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
        A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v -
          ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val σ q v) := h
  exact ⟨h, hsub, (eq_sub_iff_add_eq.mp hsub).symm⟩

set_option maxHeartbeats 15000000 in
private theorem coverDerivativeOnOriginalSections :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (J : ASDAdjoint.Geometry E)
      (Dref : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (ν : ℕ) (omega : ℝ),
    ∀ (L : ASDAdjoint.OrbifoldChart E ν omega)
      (C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E L J A.val.val Dref C →
      ∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
        ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν L.chart) (w : Model 4),
          let q := ASDAdjoint.coverPoint ν L.chart z
          let v := ASDAdjoint.coverTangent ν L.chart z w
          let Y := fderivWithin ℝ (ASDAdjoint.localLift E L T)
            (ASDAdjoint.OffAxisSource (G := G) ν L.chart) z.val w +
            C z.val w (ASDAdjoint.localLift E L T z.val)
          (L.fiberIsometry z).symm Y = Dref.val T q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ ((L.fiberIsometry z).symm Y) (σ q) =
            ASDAdjoint.derivativeAction E A.val.val T σ q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ Y (L.unitaryFrame z (σ q)) =
            L.unitaryFrame z (ASDAdjoint.derivativeAction E A.val.val T σ q v) := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro A J Dref
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro ν omega L C hC T σ hT hσ z w q v Y
  have hY : Y = L.fiberIsometry z (Dref.val T q v) := hC.2.2 T hT z w
  have hinv : (L.fiberIsometry z).symm Y = Dref.val T q v :=
    (congrArg (L.fiberIsometry z).symm hY).trans
      ((L.fiberIsometry z).symm_apply_apply _)
  have hact := Dref.property.2 T σ hT hσ q v
  refine ⟨hinv, ?_, ?_⟩
  · exact (congrArg (fun R : ASDAdjoint.Fiber E q =>
      ASDAdjoint.AdjointFiber.toEnd _ R (σ q)) hinv).trans hact
  · let U := L.unitaryFrame z
    let R := Dref.val T q v
    have hf : ASDAdjoint.AdjointFiber.toEnd _ Y = ASDAdjoint.conjugateInFrame E q U R :=
      (congrArg (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model) hY).trans
        (L.frame_conjugation z R)
    calc
      ASDAdjoint.AdjointFiber.toEnd _ Y (U (σ q)) =
          U (ASDAdjoint.AdjointFiber.toEnd _ R (U.symm (U (σ q)))) :=
        congrArg (fun f : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model => f (U (σ q))) hf
      _ = U (ASDAdjoint.AdjointFiber.toEnd _ R (σ q)) :=
        congrArg (fun y => U (ASDAdjoint.AdjointFiber.toEnd _ R y))
          (U.symm_apply_apply (σ q))
      _ = U (ASDAdjoint.derivativeAction E A.val.val T σ q v) := congrArg U hact

set_option maxHeartbeats 7000000 in
private theorem assembleTheSameAtlas :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (D : ASDGeometry.MetricData G) (ν : ℕ) (omega : ℝ)
      (bd : ASDReference.BoundaryConnections (K := K))
      (red : ASDReference.NormalReduction E) (χ : ℝ → ℝ)
      (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E),
    ∀ (μ : ASDGeometry.VolumeMeasure G) (J : ASDAdjoint.Geometry E)
      (Dref : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    ASDGeometry.MetricVolumeCondition G D.metric μ →
    ASDGeometry.MetricConditions G ν D →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omega η Abar A →
    ASDReference.EndReferenceCondition E bd A →
    (∃ atlas : ASDAdjoint.OrbifoldAtlas E ν omega,
      ASDReference.AtlasReductionCondition E D red atlas ∧
      ∀ s : Completion.Surface d,
        ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
          ASDAdjoint.CoverConnectionCondition E (atlas.charts s) J A.val.val Dref C) →
      ASDReference.JointReferenceExistenceGoal E ν omega bd := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D ν omega bd red χ η Abar A μ J Dref hμ hmetric hsmooth hsu hpar hmodel hnormal hend hatlas
  obtain ⟨atlas, hred, hcover⟩ := hatlas
  exact ⟨D, μ, red, χ, η, Abar, A, J, Dref, atlas, hmetric, hμ,
    hsmooth, hsu, hpar, hmodel, hnormal, hend, hred, hcover⟩

set_option maxHeartbeats 4000000 in
private theorem atlasUsesOriginalOrderAndDomains :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (D : ASDGeometry.MetricData G) (red : ASDReference.NormalReduction E)
      (ν : ℕ) (omega : ℝ),
    (∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
      ∀ (atlas : ASDAdjoint.OrbifoldAtlas E ν omega),
        ASDReference.AtlasReductionCondition E D red atlas →
        ∀ s : Completion.Surface d,
          (atlas.charts s).chart = D.normalCharts s ∧
          (atlas.charts s).ell = ell ∧
          ASDAdjoint.OffAxisSource (G := G) ν (atlas.charts s).chart =
            ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s) ∧
          ASDGeometry.uniformizingSource G ν (atlas.charts s).chart =
            ASDGeometry.uniformizingSource G ν (D.normalCharts s)) := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D red ν omega ell hc atlas hred s
  have he : ((atlas.charts s).ell : ℝ) = (ell : ℝ) :=
    (atlas.charts s).original_cover_integrality.symm.trans hc
  have hchart := hred.1 s
  exact ⟨hchart, Nat.cast_injective he,
    congrArg (ASDAdjoint.OffAxisSource (G := G) ν) hchart,
    congrArg (ASDGeometry.uniformizingSource G ν) hchart⟩

set_option maxHeartbeats 52000000 in
theorem canonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (D : ASDGeometry.MetricData G) (ν : ℕ) (omega : ℝ)
      (bd : ASDReference.BoundaryConnections (K := K))
      (red : ASDReference.NormalReduction E) (χ : ℝ → ℝ)
      (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E),
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    μ = Classical.choose (ASDMetricVolumeConstruction.volumeGoal (G := G) D.metric) ∧
    ASDGeometry.MetricVolumeCondition G D.metric μ ∧
    (∀ a : ASDGeometry.Complement G,
      MeasureTheory.Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict (extChartAt (𝓡 4) a).source) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G D.metric a z).det))).restrict
          (extChartAt (𝓡 4) a).target) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' ↔ μ' = μ) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' →
      (ASDConfiguration.KappaIntegrable E D.metric μ' A ↔
        ASDConfiguration.KappaIntegrable E D.metric μ A) ∧
      ASDConfiguration.kappa E D.metric μ' A = ASDConfiguration.kappa E D.metric μ A) ∧
    J = Classical.choice (AdjointGeometryConstruction.geometryGoal E) ∧
    Dref = Classical.choice (NativeAdjointConnectionConstruction.inducedConnectionGoal E J A) ∧
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E A.val.val T σ q v ∧
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val σ q v) ∧
        A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val σ q v)) ∧
    (∀ (L : ASDAdjoint.OrbifoldChart E ν omega)
      (C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E L J A.val.val Dref C →
      ∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
        ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν L.chart) (w : Model 4),
          let q := ASDAdjoint.coverPoint ν L.chart z
          let v := ASDAdjoint.coverTangent ν L.chart z w
          let Y := fderivWithin ℝ (ASDAdjoint.localLift E L T)
            (ASDAdjoint.OffAxisSource (G := G) ν L.chart) z.val w +
            C z.val w (ASDAdjoint.localLift E L T z.val)
          (L.fiberIsometry z).symm Y = Dref.val T q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ ((L.fiberIsometry z).symm Y) (σ q) =
            ASDAdjoint.derivativeAction E A.val.val T σ q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ Y (L.unitaryFrame z (σ q)) =
            L.unitaryFrame z (ASDAdjoint.derivativeAction E A.val.val T σ q v)) ∧
    (∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
      ∀ (atlas : ASDAdjoint.OrbifoldAtlas E ν omega),
        ASDReference.AtlasReductionCondition E D red atlas →
        ∀ s : Completion.Surface d,
          (atlas.charts s).chart = D.normalCharts s ∧
          (atlas.charts s).ell = ell ∧
          ASDAdjoint.OffAxisSource (G := G) ν (atlas.charts s).chart =
            ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s) ∧
          ASDGeometry.uniformizingSource G ν (atlas.charts s).chart =
            ASDGeometry.uniformizingSource G ν (D.normalCharts s)) ∧
    (ASDGeometry.MetricConditions G ν D →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omega η Abar A →
    ASDReference.EndReferenceCondition E bd A →
    (∃ atlas : ASDAdjoint.OrbifoldAtlas E ν omega,
      ASDReference.AtlasReductionCondition E D red atlas ∧
      ∀ s : Completion.Surface d,
        ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
          ASDAdjoint.CoverConnectionCondition E (atlas.charts s) J A.val.val Dref C) →
      ASDReference.JointReferenceExistenceGoal E ν omega bd) := by
  intro K d G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro D ν omega bd red χ η Abar A μ J Dref
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  obtain ⟨hchoice, hμ, hchart, huniq, hkappa⟩ := metricVolumeDeterminesKappa G E D A
  obtain ⟨hsmooth, hact⟩ := derivativeOnOriginalSections G E A J Dref
  exact ⟨hchoice, hμ, hchart, huniq, hkappa,
    AdjointGeometryConstruction.geometry_full_value E,
    NativeAdjointConnectionConstruction.nativeAdjointConnection_full_value E J A,
    hsmooth, hact, coverDerivativeOnOriginalSections G E A J Dref ν omega,
    atlasUsesOriginalOrderAndDomains G E D red ν omega,
    assembleTheSameAtlas G E D ν omega bd red χ η Abar A μ J Dref hμ⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (D : ASDGeometry.MetricData G) (ν : ℕ) (omega : ℝ)
      (bd : ASDReference.BoundaryConnections (K := K))
      (red : ASDReference.NormalReduction E) (χ : ℝ → ℝ)
      (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E),
    let μ := ASDMetricVolumeConstruction.metricVolume G D.metric
    let J := AdjointGeometryConstruction.geometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    μ = Classical.choose (ASDMetricVolumeConstruction.volumeGoal (G := G) D.metric) ∧
    ASDGeometry.MetricVolumeCondition G D.metric μ ∧
    (∀ a : ASDGeometry.Complement G,
      MeasureTheory.Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict (extChartAt (𝓡 4) a).source) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G D.metric a z).det))).restrict
          (extChartAt (𝓡 4) a).target) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' ↔ μ' = μ) ∧
    (∀ μ' : ASDGeometry.VolumeMeasure G,
      ASDGeometry.MetricVolumeCondition G D.metric μ' →
      (ASDConfiguration.KappaIntegrable E D.metric μ' A ↔
        ASDConfiguration.KappaIntegrable E D.metric μ A) ∧
      ASDConfiguration.kappa E D.metric μ' A = ASDConfiguration.kappa E D.metric μ A) ∧
    J = Classical.choice (AdjointGeometryConstruction.geometryGoal E) ∧
    Dref = Classical.choice (NativeAdjointConnectionConstruction.inducedConnectionGoal E J A) ∧
    CovariantDerivative.ContMDiffCovariantDerivative Dref.val ∞ ∧
    (∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          ASDAdjoint.derivativeAction E A.val.val T σ q v ∧
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) =
          A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v -
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val σ q v) ∧
        A.val.val (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (σ p)) q v =
          ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (σ q) +
            ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val σ q v)) ∧
    (∀ (L : ASDAdjoint.OrbifoldChart E ν omega)
      (C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E L J A.val.val Dref C →
      ∀ (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
        ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν L.chart) (w : Model 4),
          let q := ASDAdjoint.coverPoint ν L.chart z
          let v := ASDAdjoint.coverTangent ν L.chart z w
          let Y := fderivWithin ℝ (ASDAdjoint.localLift E L T)
            (ASDAdjoint.OffAxisSource (G := G) ν L.chart) z.val w +
            C z.val w (ASDAdjoint.localLift E L T z.val)
          (L.fiberIsometry z).symm Y = Dref.val T q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ ((L.fiberIsometry z).symm Y) (σ q) =
            ASDAdjoint.derivativeAction E A.val.val T σ q v ∧
          ASDAdjoint.AdjointFiber.toEnd _ Y (L.unitaryFrame z (σ q)) =
            L.unitaryFrame z (ASDAdjoint.derivativeAction E A.val.val T σ q v)) ∧
    (∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
      ∀ (atlas : ASDAdjoint.OrbifoldAtlas E ν omega),
        ASDReference.AtlasReductionCondition E D red atlas →
        ∀ s : Completion.Surface d,
          (atlas.charts s).chart = D.normalCharts s ∧
          (atlas.charts s).ell = ell ∧
          ASDAdjoint.OffAxisSource (G := G) ν (atlas.charts s).chart =
            ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s) ∧
          ASDGeometry.uniformizingSource G ν (atlas.charts s).chart =
            ASDGeometry.uniformizingSource G ν (D.normalCharts s)) ∧
    (ASDGeometry.MetricConditions G ν D →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omega η Abar A →
    ASDReference.EndReferenceCondition E bd A →
    (∃ atlas : ASDAdjoint.OrbifoldAtlas E ν omega,
      ASDReference.AtlasReductionCondition E D red atlas ∧
      ∀ s : Completion.Surface d,
        ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
          ASDAdjoint.CoverConnectionCondition E (atlas.charts s) J A.val.val Dref C) →
      ASDReference.JointReferenceExistenceGoal E ν omega bd) := canonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCanonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields
