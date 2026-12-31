import KnotHolonomy.ProofExecution20261113.OriginalMetricHalfTubePreservesTheChartConnectionOnItsBase
import KnotHolonomy.ProofExecution20261113.OriginalMetricTubeRetractionReadsTheNativeEndCenter
import KnotHolonomy.ProofExecution20261113.OriginalEverySmallCutoffRealizesTheMetricTubeAndBothEnds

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
open OriginalSmoothCutoffForTheAngularForm

namespace KnotHolonomy.ProofExecution20261113.OriginalRetractionAndAngularCutoffsPreserveTheChartConnection

universe u

open private nativeCenter from
  KnotHolonomy.ProofExecution20261113.OriginalMetricTubeRetractionReadsTheNativeEndCenter
open private readRestrictedChart reductionsOnTheTube from
  KnotHolonomy.ProofExecution20261113.OriginalEverySmallCutoffRealizesTheMetricTubeAndBothEnds

/-- The normal inverse used to project high end points also reads the radius of
the angular form. All cutoff radii use the same larger chart family and buffer. -/
theorem retractionAndAngularCutoffsPreserveTheChartConnection :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a, ∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
  ∃ F : NormalTotal d → Completion.Ambient d,
  ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
    (∀ y ∈ T.target, F (T.symm y) = y) ∧
    ∃ s : ℝ, 0 < s ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
    ∃ (g : SmoothMetric (n := 4) X) (D' : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
      ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
        (∀ a : Completion.Surface d,
          (D' a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
            ASDGeometry.normalRadius w < s / 2} ∧
          (D' a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
            (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < (s / 2) ^ 2} ∧
          Completion.surfaceMap d a ∈ (D' a).chart.target ∧
          (∀ w ∈ (D' a).chart.source,
            let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
            T.symm ((D' a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
            q (T.symm ((D' a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
            (T.symm ((D' a).chart w)).proj = p ∧
            ((D' a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
          (∀ y ∈ (D' a).chart.target,
            let x := T.symm y
            ASDGeometry.baseCoordinates ((D' a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
            ASDGeometry.normalProjection ((D' a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
            ASDGeometry.normalRadius ((D' a).chart.symm y) ^ 2 = q x ∧
            (ASDGeometry.normalProjection ((D' a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
        (⋃ a, (D' a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < (s / 2) ^ 2} ∧
        {y | y ∈ T.target ∧ q (T.symm y) < (s / 2) ^ 2} =
          F '' {x | q x < (s / 2) ^ 2} ∧
    let P : Completion.Ambient d → Completion.Ambient d :=
      fun y => Completion.surfaceMap d (T.symm y).proj
    let O := fun a : ℝ => {y | y ∈ T.target ∧ q (T.symm y) < a ^ 2}
    (ContMDiffOn (𝓡 4) (𝓡 4) ∞ P T.target ∧
    (∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a) ∧
      O a = F '' {x | q x < a ^ 2} ∧
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      (∀ y ∈ O a, P y = y ↔ q (T.symm y) = 0) ∧
      O a ⊆ ⋃ t, (D' t).chart.target) ∧
    ∀ t : Completion.Surface d,
      let L := Completion.surfaceMap d ∘ surfaceChart d t
      let C := D' t
      IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (W t) ∧
      (∀ w ∈ C.chart.source,
        baseCoordinates w ∈ W t ∧ P (C.chart w) = L (baseCoordinates w) ∧
        (∀ a : ℝ, 0 < a → (C.chart w ∈ O a ↔ normalRadius w < a)) ∧
        (∀ᶠ y in 𝓝 w, P (C.chart y) = L (baseCoordinates y)) ∧
        let f := P ∘ C.chart
        ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧
        ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
          (u : Model 4),
          b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
          b (L (baseCoordinates w)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm
              (baseCoordinates u)))) ∧
      ∀ (n : ℕ) (w : Model 4), w ∈ uniformizingSource G n C →
        ASDGeometry.normalProjection w = 0 →
        w ∈ C.chart.source ∧ baseCoordinates w ∈ W t ∧
        (∀ᶠ y in 𝓝 w, P (C.chart y) = L (baseCoordinates y)) ∧
        let f := P ∘ uniformizingMap G n C
        f =ᶠ[𝓝 w] L ∘ baseCoordinates ∧
        ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧
        ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
          (u : Model 4),
          b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
          b (L (baseCoordinates w)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm
              (baseCoordinates u)))) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        let k := ASDGeometry.endKnot (K := K) e
        let y := openEndMap (d := d) e p
        (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
        (y ∈ O a →
          (T.symm y).proj ∉ range (Completion.surfaceCore d) ∧
          ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
            ‖w.2‖ < a ∧ tubeMap k w = p.1 ∧
            (∀ u : Source, u ∈ (tubeDomainOpen k : Set Source) → tubeMap k u = p.1 → u = w) ∧
            T.symm y = ⟨endSurface d e (w.1, p.2), endNormalFrame d e (w.1, p.2) w.2⟩ ∧
            q (T.symm y) = ‖w.2‖ ^ 2 ∧
            (T.symm y).proj = endSurface d e (w.1, p.2) ∧
            P y = openEndMap (d := d) e (k w.1, p.2)) ∧
        ∀ hp : y ∉ range (Completion.surfaceMap d),
          let c := endBoundaryPoint G e p hp
          let w := tubeInverse k c
          (y ∈ O a ↔ c ∈ puncturedTube k ∧ ‖w.2‖ < a) ∧
          (y ∈ O a →
            (∃ (t : Completion.Surface d) (z : Model 4)
              (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
              (D' t).chart z = y ∧ normalChartPoint G (D' t) z hz hn = endPoint G e p hp) ∧
            tubeMap k w = p.1 ∧
            T.symm y = ⟨endSurface d e (w.1, p.2), endNormalFrame d e (w.1, p.2) w.2⟩ ∧
            q (T.symm y) = ‖w.2‖ ^ 2 ∧ 0 < q (T.symm y) ∧
            P y = openEndMap (d := d) e (k w.1, p.2))) ∧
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
  intro K d ν hν
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  obtain ⟨hgoal, W, b, A, hAchart, hW, F, T, r₀, _hr, htube, _hTF, htarget, _hzeroSource,
    _hzeroF, hzeroTarget, hzeroT, hleft, hright, _honzero, hball, hnative, s, hs, hsr,
    hinnerRadius, _hclosedFull, hcore, D, _hD, _hcover, _hopenF, _hchange, hclosed, hsub,
    _hcenter, _hsmall, g, D', horient, hconn, hmetric, hcharts, hhalfCover, hhalfF,
    _hhalfCore, _htransition, _hinverse, _hrestriction, η₀, R, hη₀, hR, heval, heval',
    hO, hH, hHO, htargets, hpos, _htrace, hbuf, hpoint, hopen, hsurf, hpre,
    hpoint', hext⟩ := OriginalMetricHalfTubePreservesTheChartConnectionOnItsBase.metricHalfTubePreservesTheChartConnectionOnItsBase d ν hν
  have hbase : ∀ t, IsOpen (W t) ∧ W t ⊆ (surfaceChart d t).source :=
    fun t => ⟨(hW t).1, (hW t).2.2.1⟩
  have hforward : ∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2} ∧
      ∀ w ∈ (D' t).chart.source,
        q (T.symm ((D' t).chart w)) = normalRadius w ^ 2 ∧
        (T.symm ((D' t).chart w)).proj = surfaceChart d t (baseCoordinates w) := by
    intro t
    refine ⟨(hcharts t).1, ?_⟩
    intro w hw
    have h := (hcharts t).2.2.2.1 w hw
    exact ⟨h.2.1, h.2.2.1⟩
  have hprojection := normalProjectionRetractsEverySmallerMetricTube d F T r₀ s W D'
    hs hsr htarget hzeroTarget hzeroT hleft hright hball hbase hforward hhalfCover
  have hnativeCenter := nativeCenter d F T r₀ s D' hs hsr htube hright hnative
    hcore (hhalfCover.trans hhalfF)
  let H := F '' {x | q x ≤ (s / 2) ^ 2}
  let X := ASDGeometry.Complement G
  let Ω := ⋃ a, {q : X | q.val ∈ (D a).chart.target}
  let V₀ := ⋃ a, (D' a).chart.target
  let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨V₀, hopen⟩
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
  obtain ⟨hspec, hend⟩ :=
    TrivialNormalReduction.trivialNormalReduction_spec.{u} G U hsurf
  have hred : red.neighborhood = U := hspec.1
  refine ⟨hgoal, W, b, A, hAchart, hW, F, T, hright, s, hs, hinnerRadius, g, D', horient,
    hconn, hmetric, hcharts, hhalfCover, hhalfF, hprojection, hnativeCenter, D, H,
    hopen, hsurf, hred, hend, hclosed, htargets, hsub, η₀, R, hO, hη₀, hR, hpos,
    hpre, heval, heval', ?_⟩
  intro ρ hρ hρs
  obtain ⟨χ, η, hχ, hbound, hone, hpositive, hzero, hη, hin, hout, hsupp, hinner, hread⟩ :=
    smoothCutoffForTheAngularForm d s hs Ω {q : X | q.val ∈ H} η₀ R D A
      hO hH hHO hbuf hη₀ hR hpoint heval ρ hρ hρs
  have hread' := readRestrictedChart d D' A Ω R χ η₀ η hpoint' heval' hin
  have hT : ∀ q ∈ Ω ∩ {q | R q < ρ}, q.val ∈ V₀ := by
    intro q hq
    have hm : q ∈ Ω ∩ {q | R q < s / 2} := ⟨hq.1, lt_of_lt_of_le hq.2 hρs⟩
    rw [← hpre] at hm
    exact hm
  have hvanish : ∀ q : X, q.val ∉ V₀ → η q = 0 := by
    intro q hq
    exact hsupp q (fun h => hq (hT q h))
  obtain ⟨hsmaller, hfull⟩ :=
    reductionsOnTheTube.{u} d b A g D' Ω R ρ χ η hρ hT hχ hone hzero hsupp hread'
  have hcarrier : (red.neighborhood : Set (Completion.Ambient d)) = V₀ :=
    congrArg (fun V : TopologicalSpace.Opens (Completion.Ambient d) =>
      (V : Set (Completion.Ambient d))) hred
  refine ⟨χ, η, hχ, hbound, hone, hpositive, hzero, hη, hin, hout, hsupp, hinner,
    hread, hread', hT, hvanish, hsmaller, hfull, hfull E red hcarrier, ?_⟩
  have hzero' : ∀ t, s ≤ t → χ t = 0 := by
    intro t ht
    exact hzero t (hρs.trans ((half_le_self hs.le).trans ht))
  exact fun e ηe hoff hpull => hext e χ ηe hzero' hoff hpull η hout hread

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a, ∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
  ∃ F : NormalTotal d → Completion.Ambient d,
  ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
    (∀ y ∈ T.target, F (T.symm y) = y) ∧
    ∃ s : ℝ, 0 < s ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
    ∃ (g : SmoothMetric (n := 4) X) (D' : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
      ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
        (∀ a : Completion.Surface d,
          (D' a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
            ASDGeometry.normalRadius w < s / 2} ∧
          (D' a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
            (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < (s / 2) ^ 2} ∧
          Completion.surfaceMap d a ∈ (D' a).chart.target ∧
          (∀ w ∈ (D' a).chart.source,
            let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
            T.symm ((D' a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
            q (T.symm ((D' a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
            (T.symm ((D' a).chart w)).proj = p ∧
            ((D' a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
          (∀ y ∈ (D' a).chart.target,
            let x := T.symm y
            ASDGeometry.baseCoordinates ((D' a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
            ASDGeometry.normalProjection ((D' a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
            ASDGeometry.normalRadius ((D' a).chart.symm y) ^ 2 = q x ∧
            (ASDGeometry.normalProjection ((D' a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
        (⋃ a, (D' a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < (s / 2) ^ 2} ∧
        {y | y ∈ T.target ∧ q (T.symm y) < (s / 2) ^ 2} =
          F '' {x | q x < (s / 2) ^ 2} ∧
    let P : Completion.Ambient d → Completion.Ambient d :=
      fun y => Completion.surfaceMap d (T.symm y).proj
    let O := fun a : ℝ => {y | y ∈ T.target ∧ q (T.symm y) < a ^ 2}
    (ContMDiffOn (𝓡 4) (𝓡 4) ∞ P T.target ∧
    (∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a) ∧
      O a = F '' {x | q x < a ^ 2} ∧
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      (∀ y ∈ O a, P y = y ↔ q (T.symm y) = 0) ∧
      O a ⊆ ⋃ t, (D' t).chart.target) ∧
    ∀ t : Completion.Surface d,
      let L := Completion.surfaceMap d ∘ surfaceChart d t
      let C := D' t
      IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (W t) ∧
      (∀ w ∈ C.chart.source,
        baseCoordinates w ∈ W t ∧ P (C.chart w) = L (baseCoordinates w) ∧
        (∀ a : ℝ, 0 < a → (C.chart w ∈ O a ↔ normalRadius w < a)) ∧
        (∀ᶠ y in 𝓝 w, P (C.chart y) = L (baseCoordinates y)) ∧
        let f := P ∘ C.chart
        ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧
        ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
          (u : Model 4),
          b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
          b (L (baseCoordinates w)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm
              (baseCoordinates u)))) ∧
      ∀ (n : ℕ) (w : Model 4), w ∈ uniformizingSource G n C →
        ASDGeometry.normalProjection w = 0 →
        w ∈ C.chart.source ∧ baseCoordinates w ∈ W t ∧
        (∀ᶠ y in 𝓝 w, P (C.chart y) = L (baseCoordinates y)) ∧
        let f := P ∘ uniformizingMap G n C
        f =ᶠ[𝓝 w] L ∘ baseCoordinates ∧
        ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧
        ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
          (u : Model 4),
          b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
          b (L (baseCoordinates w)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm
              (baseCoordinates u)))) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        let k := ASDGeometry.endKnot (K := K) e
        let y := openEndMap (d := d) e p
        (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
        (y ∈ O a →
          (T.symm y).proj ∉ range (Completion.surfaceCore d) ∧
          ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
            ‖w.2‖ < a ∧ tubeMap k w = p.1 ∧
            (∀ u : Source, u ∈ (tubeDomainOpen k : Set Source) → tubeMap k u = p.1 → u = w) ∧
            T.symm y = ⟨endSurface d e (w.1, p.2), endNormalFrame d e (w.1, p.2) w.2⟩ ∧
            q (T.symm y) = ‖w.2‖ ^ 2 ∧
            (T.symm y).proj = endSurface d e (w.1, p.2) ∧
            P y = openEndMap (d := d) e (k w.1, p.2)) ∧
        ∀ hp : y ∉ range (Completion.surfaceMap d),
          let c := endBoundaryPoint G e p hp
          let w := tubeInverse k c
          (y ∈ O a ↔ c ∈ puncturedTube k ∧ ‖w.2‖ < a) ∧
          (y ∈ O a →
            (∃ (t : Completion.Surface d) (z : Model 4)
              (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
              (D' t).chart z = y ∧ normalChartPoint G (D' t) z hz hn = endPoint G e p hp) ∧
            tubeMap k w = p.1 ∧
            T.symm y = ⟨endSurface d e (w.1, p.2), endNormalFrame d e (w.1, p.2) w.2⟩ ∧
            q (T.symm y) = ‖w.2‖ ^ 2 ∧ 0 < q (T.symm y) ∧
            P y = openEndMap (d := d) e (k w.1, p.2))) ∧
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
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := retractionAndAngularCutoffsPreserveTheChartConnection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRetractionAndAngularCutoffsPreserveTheChartConnection
