import KnotHolonomy.ProofExecution20261113.OriginalTheSameReducedAtlasAndItsJointReference
import KnotHolonomy.ProofExecution20261113.OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function Bundle Manifold MeasureTheory
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry
open ASDAdjoint (OffAxisSource coverPoint coverTangent)
open scoped Matrix InnerProductSpace
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ProofExecution20261113
open OriginalTheSameReducedAtlasAndItsJointReference
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalTheDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts

universe u

/-- Specialize the simultaneous pullback identity at the order of this atlas.
Keep the radius and the smooth coefficient supplied by the chosen chart. -/
private theorem axisAtTheAtlasOrder :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ}
    (atlas : OrbifoldAtlas E ν omegaReal),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (W : Completion.Surface d → Set (Model 2))
      (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ∀ (P : Completion.Ambient d → Completion.Ambient d)
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (b₀ : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (ψ : Completion.Ambient d → ℝ) (V : Set (Completion.Ambient d)),
    (∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := (atlas.charts t).chart
      let a := fun y : Model 2 => (b₀ (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (ASDGeometry.normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → ASDGeometry.normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            ψ (D w) = 1 ∧ α (D w) = ((b₀ (P (D w))).comp (mfderiv (𝓡 4) (𝓡 4) P (D w))) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (ASDGeometry.normalProjection w ≠ 0 → ∀ u : Model 4,
              α (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) →
    ∀ t : Completion.Surface d,
      let C := (atlas.charts t).chart
      let Ω := uniformizingSource G ν C
      let Φ := uniformizingMap G ν C
      ∃ B₀ : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B₀ (baseCoordinates ⁻¹' W t) ∧
        ∀ z ∈ Ω, normalProjection z = 0 →
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ Ω ∧ baseCoordinates w ∈ W t ∧
            (normalProjection w ≠ 0 → ∀ v : Model 4,
              α (Φ w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B₀ w v) := by
  intro K d G E ν omegaReal atlas W α P L₀ b₀ ψ V hactual t
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨_ha, B, hB, _hbase, _hnormal, _hinvariant, hballs⟩ := hactual t
  refine ⟨B, hB, ?_⟩
  intro z hz hzero
  obtain ⟨r, hr, hball⟩ := hballs ν z hz hzero
  refine ⟨r, hr, ?_⟩
  intro w hw
  obtain ⟨hsource, _hV, hW, _hψ, _hα, _hP, _hcomp, _hsmooth, heq⟩ := hball w hw
  exact ⟨hsource, hW, heq⟩

/-- The coefficient chosen in each chart acts on every smooth adjoint section.
The measure, adjoint bundle and derivative are fixed before this choice. -/
private theorem canonicalLifts :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : ASDSectors.FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (D : ASDGeometry.MetricData G) (ν : ℕ) (omega : ℝ)
      (_bd : ASDReference.BoundaryConnections (K := K))
      (_red : ASDReference.NormalReduction E) (_χ : ℝ → ℝ)
      (_η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (_Abar : ASDReference.AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E),
    ∀ (atlas : OrbifoldAtlas E ν omega),
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J A.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J A.val.val Dref B) →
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
    ∀ t : Completion.Surface d,
      let L := atlas.charts t
      ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition E L J A.val.val Dref C ∧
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
  intro K d G E D ν omega bd red χ η Abar A atlas hcover
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let J := AdjointGeometryConstruction.geometry E
  let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
  obtain ⟨hchoice, hμ, hchart, huniq, hkappa, hgeom, hnative, hsmooth,
      haction, hlift, _hdomains, _assemble⟩ :=
    OriginalCanonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields.canonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields
      G E D ν omega bd red χ η Abar A
  refine ⟨hchoice, hμ, hchart, huniq, hkappa, hgeom, hnative, hsmooth, haction, ?_⟩
  intro t
  obtain ⟨C, hC⟩ := hcover J Dref t
  exact ⟨C, hC, hlift (atlas.charts t) C hC⟩

/-- Use the actual angular model and the ambient diagonal covector on the
same reduced atlas. The reference and joint goals are accompanied by the
fields with their original connection arguments still visible. -/
theorem theDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (V₀ : Set (Completion.Ambient d)) (hT : IsOpen V₀)
      (hsurf : range (Completion.surfaceMap d) ⊆ V₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U₀ : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U₀ hsurf
    ∀ (ν : ℕ) (omegaReal : ℝ) (D : ASDGeometry.MetricData G) (atlas : OrbifoldAtlas E ν omegaReal),
    ASDReference.AtlasReductionCondition E D red atlas →
    ASDGeometry.MetricConditions G ν D →
    ∀ (W : Completion.Surface d → Set (Model 2)),
    (∀ t, IsOpen (W t)) →
    (∀ t, ContDiff ℝ ∞ (D.normalConnections t)) →
    ∀ (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    ∀ (P : Completion.Ambient d → Completion.Ambient d)
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (b₀ : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (ψ : Completion.Ambient d → ℝ) (V : Set (Completion.Ambient d)),
    (∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := (atlas.charts t).chart
      let a := fun y : Model 2 => (b₀ (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (ASDGeometry.normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → ASDGeometry.normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            ψ (D w) = 1 ∧ α (D w) = ((b₀ (P (D w))).comp (mfderiv (𝓡 4) (𝓡 4) P (D w))) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (ASDGeometry.normalProjection w ≠ 0 → ∀ u : Model 4,
              α (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (t : Completion.Surface d) (x : Model 4)
      (hx : x ∈ (D.normalCharts t).chart.source)
      (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D.normalCharts t) x hx hn)
        (normalChartVector G (D.normalCharts t) x hx hn v) =
        χ (normalRadius x) *
          (ASDGeometry.angularCoefficient x v +
            D.normalConnections t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    (∀ t, (atlas.charts t).ell = ell) →
    (∀ t : Completion.Surface d,
      let C := atlas.charts t
      let θ := fun z : OffAxisSource (G := G) ν C.chart =>
        CompatibleCover.normalPhase (normalProjection z.val)
      ∀ z : OffAxisSource (G := G) ν C.chart,
        C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z))) →
    ASDReference.AngularModelCondition E D red χ η →
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{u} d V₀ hT hsurf η α omegaReal bd ηe bEnd Abar A →
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J A.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J A.val.val Dref B) ∧
    ASDReference.ReferenceExistenceGoal E D omegaReal bd ∧
    ASDReference.JointReferenceExistenceGoal E ν omegaReal bd ∧
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
    ASDReference.AmbientSU2Condition E Abar ∧
    ASDReference.ParallelReduction E red Abar ∧
    ASDReference.NormalReferenceEquation E red omegaReal η Abar A ∧
    ASDReference.EndReferenceCondition E bd A ∧
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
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
    ∀ t : Completion.Surface d,
      let L := atlas.charts t
      ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition E L J A.val.val Dref C ∧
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
  intro K d G V₀ hT hsurf E U₀ red ν omegaReal D atlas hReduction hmetric
    W hW hconn α hα P L₀ b₀ ψ V hactual ρ hρ χ hχ hone η hη F houter hF
    ell U hu hi hell hframe hangular bd ηe bEnd Abar A href
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have haxis := axisAtTheAtlasOrder E atlas W α P L₀ b₀ ψ V hactual
  obtain ⟨hsmooth, hsu, hpar, hnormal, hend, hcoord, _rest⟩ := href
  have hboth := theSameReducedAtlasAndItsJointReference E D red atlas hReduction
    W hW hconn α hα haxis ρ hρ χ hχ hone η hη F houter hF ell U hu hi hell hframe A hcoord
  have hjoint := hboth.2 bd Abar hmetric hsmooth hsu hpar hangular hnormal hend
  have hreference : ASDReference.ReferenceExistenceGoal E D omegaReal bd :=
    ⟨red, χ, η, Abar, A, hsmooth, hsu, hpar, hangular, hnormal, hend⟩
  refine ⟨fun J Dref t => hboth.1 J Dref t, hreference, hjoint, hsmooth, hsu, hpar,
    hnormal, hend, ?_⟩
  exact canonicalLifts G E D ν omegaReal bd red χ η Abar A atlas hboth.1

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (V₀ : Set (Completion.Ambient d)) (hT : IsOpen V₀)
      (hsurf : range (Completion.surfaceMap d) ⊆ V₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U₀ : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U₀ hsurf
    ∀ (ν : ℕ) (omegaReal : ℝ) (D : ASDGeometry.MetricData G) (atlas : OrbifoldAtlas E ν omegaReal),
    ASDReference.AtlasReductionCondition E D red atlas →
    ASDGeometry.MetricConditions G ν D →
    ∀ (W : Completion.Surface d → Set (Model 2)),
    (∀ t, IsOpen (W t)) →
    (∀ t, ContDiff ℝ ∞ (D.normalConnections t)) →
    ∀ (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    ∀ (P : Completion.Ambient d → Completion.Ambient d)
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (b₀ : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (ψ : Completion.Ambient d → ℝ) (V : Set (Completion.Ambient d)),
    (∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := (atlas.charts t).chart
      let a := fun y : Model 2 => (b₀ (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (ASDGeometry.normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → ASDGeometry.normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            ψ (D w) = 1 ∧ α (D w) = ((b₀ (P (D w))).comp (mfderiv (𝓡 4) (𝓡 4) P (D w))) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (ASDGeometry.normalProjection w ≠ 0 → ∀ u : Model 4,
              α (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (t : Completion.Surface d) (x : Model 4)
      (hx : x ∈ (D.normalCharts t).chart.source)
      (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D.normalCharts t) x hx hn)
        (normalChartVector G (D.normalCharts t) x hx hn v) =
        χ (normalRadius x) *
          (ASDGeometry.angularCoefficient x v +
            D.normalConnections t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    (∀ t, (atlas.charts t).ell = ell) →
    (∀ t : Completion.Surface d,
      let C := atlas.charts t
      let θ := fun z : OffAxisSource (G := G) ν C.chart =>
        CompatibleCover.normalPhase (normalProjection z.val)
      ∀ z : OffAxisSource (G := G) ν C.chart,
        C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z))) →
    ASDReference.AngularModelCondition E D red χ η →
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{u} d V₀ hT hsurf η α omegaReal bd ηe bEnd Abar A →
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J A.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J A.val.val Dref B) ∧
    ASDReference.ReferenceExistenceGoal E D omegaReal bd ∧
    ASDReference.JointReferenceExistenceGoal E ν omegaReal bd ∧
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
    ASDReference.AmbientSU2Condition E Abar ∧
    ASDReference.ParallelReduction E red Abar ∧
    ASDReference.NormalReferenceEquation E red omegaReal η Abar A ∧
    ASDReference.EndReferenceCondition E bd A ∧
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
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
    ∀ t : Completion.Surface d,
      let L := atlas.charts t
      ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition E L J A.val.val Dref C ∧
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
            L.unitaryFrame z (ASDAdjoint.derivativeAction E A.val.val T σ q v) := theDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheDiagonalReferenceOnTheActualAtlasHasItsCanonicalVolumeAndNativeLifts
