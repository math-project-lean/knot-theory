import KnotHolonomy.ProofExecution20261113.OriginalRetractionAndAngularCutoffsPreserveTheChartConnection
import KnotHolonomy.ProofExecution20261113.OriginalTheMetricRetractionAndAngularCutoffsShareOneNormalInverse
import KnotHolonomy.ProofExecution20261113.OriginalActualTubeOverlapsCarrySmoothChangesAndUnitaryTransport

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

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf
open OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws
open OriginalMetricHalfTubeRetainsTheSameNormalInverse
open OriginalHighTubePointsReadTheirNativeEndCoordinates
open OriginalSmallNativeTubeLiesInTheAdaptedChartUnion
open OriginalNormalProjectionRetractsEverySmallerMetricTube
open OriginalTheMetricRetractionAndAngularCutoffsShareOneNormalInverse
open OriginalActualTubeOverlapsCarrySmoothChangesAndUnitaryTransport
open OriginalRetractionAndAngularCutoffsPreserveTheChartConnection
open ASDAdjoint

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeSupportsPhaseChangesRetractionAndBothAngularEnds

universe u

/-- On this fixed metric the chart changes realize smooth phase ratios in
both directions. The high end projection and the angular pullback laws below
refer to that very same family of charts. -/
theorem oneMetricTubeSupportsPhaseChangesRetractionAndBothAngularEnds :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a, ∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
  ∃ s : ℝ, 0 < s ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
    ∃ (g : SmoothMetric (n := 4) X) (D' : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
      ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
    let θ := fun z : Model 4 => CompatibleCover.normalPhase (ASDGeometry.normalProjection z)
    let valid := fun (A B : ASDGeometry.AdaptedNormalChart G)
        (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle) =>
      e.source ⊆ ASDGeometry.uniformizingSource G ν A ∧
      e.target ⊆ ASDGeometry.uniformizingSource G ν B ∧
      ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source,
        ASDGeometry.uniformizingMap G ν B (e x) =
          ASDGeometry.uniformizingMap G ν A x) ∧
      ContDiffOn ℝ ∞ (fun x => (h x : ℂ)) e.source ∧
      ∀ (x : OffAxisSource (G := G) ν A) (y : OffAxisSource (G := G) ν B),
        x.val ∈ e.source → y.val = e x.val → θ y.val / θ x.val = h x.val
    (∀ (s t : Completion.Surface d) (z w : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (D' s) →
      w ∈ ASDGeometry.uniformizingSource G ν (D' t) →
      ASDGeometry.uniformizingMap G ν (D' t) w =
        ASDGeometry.uniformizingMap G ν (D' s) z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid (D' s) (D' t) e h) ∧
    (∀ (s t : Completion.Surface d) (z w : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (D' s) →
      w ∈ ASDGeometry.uniformizingSource G ν (D' t) →
      ASDGeometry.uniformizingMap G ν (D' t) w =
        ASDGeometry.uniformizingMap G ν (D' s) z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid (D' s) (D' t) e h ∧
        valid (D' t) (D' s) e.symm (fun y => (h (e.symm y))⁻¹)) ∧
    (∀ ρ : ℝ, ρ ≤ s / 2 →
      ρ < s ∧ ∀ e, ρ < innerRadius (ASDGeometry.endKnot (K := K) e)) ∧
    ∃ (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d),
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a)) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) ∧
    (∀ t, IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t) ∧
      ∀ (ν : ℕ) (z : Model 4), z ∈ uniformizingSource G ν (D' t) →
        ASDGeometry.normalProjection z = 0 → baseCoordinates z ∈ W t ∧
        (∀ᶠ w in 𝓝 z, P ((D' t).chart w) = L₀ t (baseCoordinates w))) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      O a ⊆ ⋃ t, (D' t).chart.target) ∧
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) ∧
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) ∧
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) ∧
    ∃ (D : Completion.Surface d → AdaptedNormalChart G)
      (H : Set (Completion.Ambient d)),
    let V₀ := ⋃ a, (D' a).chart.target
    ∃ (hT : IsOpen V₀) (hsurf : range (Completion.surfaceMap d) ⊆ V₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    red.neighborhood = U ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    let Ω := ⋃ a, {q : X | q.val ∈ (D a).chart.target}
    IsClosed H ∧ V₀ ⊆ H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    ∃ (η₀ : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : X → ℝ),
    IsOpen Ω ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) X => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) X → X) ⁻¹' Ω) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R Ω ∧
    (∀ q ∈ Ω, 0 < R q) ∧
    {q : X | q.val ∈ V₀} = Ω ∩ {q | R q < s / 2} ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D a) x hx hn)
        (normalChartVector G (D a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) X => η t.proj t.2) ∧
      (∀ q ∈ Ω, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ Ω, η q = 0) ∧
      (∀ q ∉ Ω ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ Ω, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ V₀) ∧
      (∀ q : X, q.val ∉ V₀ → η q = 0) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) ⊆ V₀ →
        (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) = V₀ →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro K d ν hν G _X
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  have hgoal : MetricGoal G ν :=
    (metricRetractionAndAngularCutoffsShareOneNormalInverse.{u} d ν hν).1
  obtain ⟨W, b, A, hAchart, hW, F, T, hright, s, hs, hinner, g, D', horient, hconn,
    hmetric, hcharts, _hcover, _himage, hprojection, hcenter, hang⟩ :=
    (retractionAndAngularCutoffsPreserveTheChartConnection.{u} d ν hν).2
  have hbase : ∀ i, W i ⊆ (surfaceChart d i).source :=
    fun i => (hW i).2.2.1
  have hforward : ∀ i, (D' i).chart.target ⊆ T.target ∧
      ∀ x ∈ (D' i).chart.source,
        baseCoordinates x ∈ W i ∧
        let p := surfaceChart d i (baseCoordinates x)
        T.symm ((D' i).chart x) =
          ⟨p, normalVector d i p (ASDGeometry.normalProjection x)⟩ := by
    intro i
    constructor
    · intro y hy
      rw [(hcharts i).2.1] at hy
      exact hy.1
    · intro x hx
      have hinv := (hcharts i).2.2.2.1 x hx
      rw [(hcharts i).1] at hx
      exact ⟨hx.1, hinv.1⟩
  have hlifts := actualTubeOverlapsCarrySmoothChangesAndUnitaryTransport.{u}
    d F T W D' hright hbase hforward ν hν
  refine ⟨hgoal, W, b, A, hAchart, hW, s, hs, hinner, g, D', horient, hconn, hmetric, ?_⟩
  intro θ valid
  have hpairs :
    (∀ (s t : Completion.Surface d) (z w : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (D' s) →
      w ∈ ASDGeometry.uniformizingSource G ν (D' t) →
      ASDGeometry.uniformizingMap G ν (D' t) w =
        ASDGeometry.uniformizingMap G ν (D' s) z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid (D' s) (D' t) e h ∧
        valid (D' t) (D' s) e.symm (fun y => (h (e.symm y))⁻¹)) := by
    intro i j z w hz hw heq
    obtain ⟨_V, h, e, _hse, _hsi, _hsz, _hzw, _hh, _hrot, _hreverse,
      hze, hew, _hwt, _hdwz, hsrc, htgt, hd, hdi, hmap, hback, _hread, _hrevBase,
      ha, _hai, hinv, _hchange, hchangeInv, _hrestrict, _htransport, hgraph⟩ :=
      hlifts i j z w hz hw heq
    let a := fun t : Model 4 => h (baseCoordinates t)
    refine ⟨e, a, hze, hew, ⟨hsrc, htgt, hd, hdi, hmap, ha, ?_⟩,
      ⟨htgt, hsrc, hdi, hd, hback, hinv, ?_⟩⟩
    · intro x y hx hy
      exact (hgraph x y hx hy).2.2.1
    · intro x y hx hy
      have hb : θ (e.symm x.val) = (a (e.symm x.val))⁻¹ * θ x.val :=
        (hchangeInv x.val hx x.property).2
      change θ y.val / θ x.val = (a (e.symm x.val))⁻¹
      rw [hy, hb, mul_div_cancel_right]
  let P : Completion.Ambient d → Completion.Ambient d :=
    fun y => Completion.surfaceMap d (T.symm y).proj
  let O := fun a : ℝ => {y | y ∈ T.target ∧ q (T.symm y) < a ^ 2}
  let L₀ := fun t => Completion.surfaceMap d ∘ surfaceChart d t
  obtain ⟨_hsmooth, _hfix, hsmall, hlocal⟩ := hprojection
  have hradii : ∀ ρ : ℝ, ρ ≤ s / 2 →
      ρ < s ∧ ∀ e, ρ < innerRadius (ASDGeometry.endKnot (K := K) e) := by
    intro ρ hρ
    have hlt := hρ.trans_lt (half_lt_self hs)
    exact ⟨hlt, fun e => hlt.trans_le (hinner e)⟩
  refine ⟨?_, hpairs, hradii, P, O, L₀, ?_, ?_, ?_, ?_, fun _ => rfl,
    fun t => (hcharts t).1, ?_, hang⟩
  · intro i j z w hz hw heq
    obtain ⟨e, h, hze, hew, hvalid, _⟩ := hpairs i j z w hz hw heq
    exact ⟨e, h, hze, hew, hvalid⟩
  · intro a ha has
    obtain ⟨ho, hsub, hsmooth, _⟩ := hsmall a ha has
    exact ⟨ho, hsub, hsmooth⟩
  · intro a ha has e p ht
    obtain ⟨hiff, hread, _⟩ := hcenter a ha has e p ht
    refine ⟨hiff, ?_⟩
    intro hy
    obtain ⟨_, w, hw, _, hmap, _, _, _, _, hvalue⟩ := hread hy
    exact ⟨w, hw, hmap, hvalue⟩
  · intro t
    obtain ⟨ho, hl, _, haxis⟩ := hlocal t
    refine ⟨ho, hl, ?_⟩
    intro n z hz hn
    obtain ⟨_, hb, hevent, _⟩ := haxis n z hz hn
    exact ⟨hb, hevent⟩
  · intro a ha has
    obtain ⟨_, _, _, _, hm, hid, _, hsub⟩ := hsmall a ha has
    exact ⟨hm, hid, hsub⟩
  · intro t w hw
    obtain ⟨_, hval, hrad, _⟩ := (hlocal t).2.2.1 w hw
    exact ⟨hval, hrad⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a, ∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
  ∃ s : ℝ, 0 < s ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
    ∃ (g : SmoothMetric (n := 4) X) (D' : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
      ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
    let θ := fun z : Model 4 => CompatibleCover.normalPhase (ASDGeometry.normalProjection z)
    let valid := fun (A B : ASDGeometry.AdaptedNormalChart G)
        (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle) =>
      e.source ⊆ ASDGeometry.uniformizingSource G ν A ∧
      e.target ⊆ ASDGeometry.uniformizingSource G ν B ∧
      ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source,
        ASDGeometry.uniformizingMap G ν B (e x) =
          ASDGeometry.uniformizingMap G ν A x) ∧
      ContDiffOn ℝ ∞ (fun x => (h x : ℂ)) e.source ∧
      ∀ (x : OffAxisSource (G := G) ν A) (y : OffAxisSource (G := G) ν B),
        x.val ∈ e.source → y.val = e x.val → θ y.val / θ x.val = h x.val
    (∀ (s t : Completion.Surface d) (z w : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (D' s) →
      w ∈ ASDGeometry.uniformizingSource G ν (D' t) →
      ASDGeometry.uniformizingMap G ν (D' t) w =
        ASDGeometry.uniformizingMap G ν (D' s) z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid (D' s) (D' t) e h) ∧
    (∀ (s t : Completion.Surface d) (z w : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (D' s) →
      w ∈ ASDGeometry.uniformizingSource G ν (D' t) →
      ASDGeometry.uniformizingMap G ν (D' t) w =
        ASDGeometry.uniformizingMap G ν (D' s) z →
      ∃ (e : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
        z ∈ e.source ∧ e z = w ∧ valid (D' s) (D' t) e h ∧
        valid (D' t) (D' s) e.symm (fun y => (h (e.symm y))⁻¹)) ∧
    (∀ ρ : ℝ, ρ ≤ s / 2 →
      ρ < s ∧ ∀ e, ρ < innerRadius (ASDGeometry.endKnot (K := K) e)) ∧
    ∃ (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d))
      (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d),
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a)) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) ∧
    (∀ t, IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t) ∧
      ∀ (ν : ℕ) (z : Model 4), z ∈ uniformizingSource G ν (D' t) →
        ASDGeometry.normalProjection z = 0 → baseCoordinates z ∈ W t ∧
        (∀ᶠ w in 𝓝 z, P ((D' t).chart w) = L₀ t (baseCoordinates w))) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      O a ⊆ ⋃ t, (D' t).chart.target) ∧
    (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) ∧
    (∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) ∧
    (∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) ∧
    ∃ (D : Completion.Surface d → AdaptedNormalChart G)
      (H : Set (Completion.Ambient d)),
    let V₀ := ⋃ a, (D' a).chart.target
    ∃ (hT : IsOpen V₀) (hsurf : range (Completion.surfaceMap d) ⊆ V₀),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    red.neighborhood = U ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    let Ω := ⋃ a, {q : X | q.val ∈ (D a).chart.target}
    IsClosed H ∧ V₀ ⊆ H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    ∃ (η₀ : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : X → ℝ),
    IsOpen Ω ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) X => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) X → X) ⁻¹' Ω) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R Ω ∧
    (∀ q ∈ Ω, 0 < R q) ∧
    {q : X | q.val ∈ V₀} = Ω ∩ {q | R q < s / 2} ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D a) x hx hn)
        (normalChartVector G (D a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) X => η t.proj t.2) ∧
      (∀ q ∈ Ω, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ Ω, η q = 0) ∧
      (∀ q ∉ Ω ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ Ω, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ V₀) ∧
      (∀ q : X, q.val ∉ V₀ → η q = 0) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) ⊆ V₀ →
        (∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) = V₀ →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := oneMetricTubeSupportsPhaseChangesRetractionAndBothAngularEnds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeSupportsPhaseChangesRetractionAndBothAngularEnds
