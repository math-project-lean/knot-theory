import KnotHolonomy.ProofExecution20261113.OriginalPositiveSubtubeRetainsTheScalarConnectionAndBothEndLaws
import KnotHolonomy.ProofExecution20261113.OriginalMetricHalfTubeRetainsTheSameNormalInverse
import KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusNormalConvention
import KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSubtubeFitsBothMetricsAndAngularForms
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleTubeDataRealizeMetricAndAngularForm
import KnotHolonomy.ProofExecution20261113.OriginalPositiveMetricAndAngularFormOnOneTube
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesBothAngularEndLaws
import KnotHolonomy.ProofExecution20261113.OriginalPositiveSubtubeRetainsItsNormalInverseAndBothEndLaws

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

open OriginalNativeAngularFormVanishesOutsideTheAdaptedChartUnion
open OriginalNormalChartReadsTheNativeAngularFormAboveHalf
open OriginalCompatibleTubeDataRealizeMetricAndAngularForm
open OriginalPositiveSubtubeRetainsItsNormalInverseAndBothEndLaws

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricHalfTubePreservesTheChartConnectionOnItsBase

open private closedBuffer halfTube from
  KnotHolonomy.ProofExecution20261113.OriginalPositiveMetricAndAngularFormOnOneTube
open private chartTrace ambientTube from
  KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesBothAngularEndLaws

open private restrictTarget restrictCover from
  KnotHolonomy.ProofExecution20261113.OriginalMetricHalfTubeRetainsTheSameNormalInverse

set_option maxHeartbeats 42000000 in
theorem metricHalfTubePreservesTheChartConnectionOnItsBase :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  let P := ASDGeometry.Complement G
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
  ∃ r₀ : ℝ, 0 < r₀ ∧
    (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
    EqOn T F T.source ∧
    T.target = F '' T.source ∧
    range z ⊆ T.source ∧
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    range (Completion.surfaceMap d) ⊆ T.target ∧
    (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
    (∀ x ∈ T.source, T.symm (F x) = x) ∧
    (∀ y ∈ T.target, F (T.symm y) = y) ∧
    (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
    (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) ∧
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
    ∃ s : ℝ, 0 < s ∧ s ≤ r₀ ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
      IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
        (∀ a : Completion.Surface d,
          (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
            ASDGeometry.normalRadius w < s} ∧
          (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
            (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
          Completion.surfaceMap d a ∈ (D a).chart.target ∧
          (∀ w ∈ (D a).chart.source,
            let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
            T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
            q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
            (T.symm ((D a).chart w)).proj = p ∧
            ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
          (∀ y ∈ (D a).chart.target,
            let x := T.symm y
            ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
            ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
            ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
            (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
        (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} ∧
        {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} ∧
        (∀ (a c : Completion.Surface d) (x : Model 4),
          x ∈ (D c).chart.source →
          (D c).chart x ∈ (D a).chart.target →
          let f := (D a).chart.symm ∘ (D c).chart
          let p := surfaceChart d c ∘ baseCoordinates
          baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
          p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
          (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
            normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y)))) ∧
        let H := F '' {x | q x ≤ (s / 2) ^ 2}
    IsClosed H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) ∧
    ∃ (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G),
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
        (∀ y ∈ (⋃ a, (D' a).chart.target),
          (projBase ∘ T.symm) y ∈ range (Completion.surfaceCore d) → h y < 1 / 2) ∧
        (∀ (a c : Completion.Surface d) (x : Model 4),
          x ∈ (D' c).chart.source →
          (D' c).chart x ∈ (D' a).chart.target →
          let f := (D' a).chart.symm ∘ (D' c).chart
          let p := surfaceChart d c ∘ baseCoordinates
          f x ∈ (D' a).chart.source ∧ (D' a).chart (f x) = (D' c).chart x ∧
          baseCoordinates (f x) = (surfaceChart d a).symm (p x) ∧
          ASDGeometry.normalProjection (f x) =
            normalCoordinates d a (p x) (normalVector d c (p x) (ASDGeometry.normalProjection x)) ∧
          baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
          p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
          (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
            normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y)))) ∧
    (∀ (a c : Completion.Surface d) (y : Completion.Ambient d),
      y ∈ (D' a).chart.target → y ∈ (D' c).chart.target →
      let w := (D' a).chart.symm y
      let u := (D' c).chart.symm y
      let p := surfaceChart d c (baseCoordinates u)
      (T.symm y).proj = p ∧
      surfaceChart d a (baseCoordinates w) = p ∧
      baseCoordinates w = (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection w =
        normalCoordinates d a p (normalVector d c p (ASDGeometry.normalProjection u)) ∧
      normalRadius w ^ 2 = normalRadius u ^ 2) ∧
      (∀ a : Completion.Surface d,
        (∀ z, (D' a).chart z = (D a).chart z) ∧
        (∀ y, (D' a).chart.symm y = (D a).chart.symm y) ∧
        (D' a).chart.source = (D a).chart.source ∩ {z | normalRadius z < s / 2} ∧
        (D' a).chart.target = (D a).chart.target ∩
          (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2} ∧
        (D' a).chart.target = (D a).chart.target ∩ (D a).chart.symm ⁻¹' (D' a).chart.source ∧
        (∀ z : Model 4, z 2 = 0 → z 3 = 0 →
          (z ∈ (D' a).chart.source ↔ z ∈ (D a).chart.source)) ∧
        (∀ x : Completion.Surface d,
          Completion.surfaceMap d x ∈ (D' a).chart.target ↔
            Completion.surfaceMap d x ∈ (D a).chart.target) ∧
        (∀ z ∈ (D' a).chart.source, z ∈ (D a).chart.source ∧ normalRadius z < s / 2) ∧
        ∀ (z : Model 4) (hz' : z ∈ (D' a).chart.source)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          normalChartPoint G (D' a) z hz' hn = normalChartPoint G (D a) z hz hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D' a) z hz' hn u : Model 4) =
              normalChartVector G (D a) z hz hn u) ∧
          (Bijective (normalChartVector G (D' a) z hz' hn) ↔
            Bijective (normalChartVector G (D a) z hz hn)) ∧
          (∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
              (u v : Model 4),
            B (normalChartPoint G (D' a) z hz' hn)
              (normalChartVector G (D' a) z hz' hn u)
              (normalChartVector G (D' a) z hz' hn v) =
            B (normalChartPoint G (D a) z hz hn)
              (normalChartVector G (D a) z hz hn u)
              (normalChartVector G (D a) z hz hn v)) ∧
          (∀ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (u : Model 4),
            η (normalChartPoint G (D' a) z hz' hn)
              (normalChartVector G (D' a) z hz' hn u) =
            η (normalChartPoint G (D a) z hz hn)
              (normalChartVector G (D a) z hz hn u)) ∧
          ∀ R : P → ℝ, R (normalChartPoint G (D' a) z hz' hn) =
            R (normalChartPoint G (D a) z hz hn)) ∧
      let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
      ∃ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
      IsOpen O ∧ IsClosed {q : P | q.val ∈ H} ∧
      {q : P | q.val ∈ H} ⊆ O ∧
      (⋃ a, (D' a).chart.target) ⊆ H ∧
      (∀ q ∈ O, 0 < R q) ∧
      (⋃ a, {q : P | q.val ∈ (D' a).chart.target}) =
        O ∩ {q | R q < s / 2} ∧
      O ∩ {q | R q < s / 2} ⊆ {q : P | q.val ∈ H} ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        normalChartPoint G (D a) x hx hn ∈ O) ∧
      let T := ⋃ a, (D' a).chart.target
      IsOpen T ∧ range (Completion.surfaceMap d) ⊆ T ∧
      {q : P | q.val ∈ T} = O ∩ {q | R q < s / 2} ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        normalChartPoint G (D' a) x hx hn ∈ O) ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (χ : ℝ → ℝ) (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ t, s ≤ t → χ t = 0) →
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
        ∀ η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          (∀ q, q ∉ O → η q = 0) →
          (∀ (a : Completion.Surface d) (z : Model 4)
            (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
            (u : Model 4),
            η (normalChartPoint G (D a) z hz hn) (normalChartVector G (D a) z hz hn u) =
              χ (normalRadius z) *
                (angularCoefficient z u + A a (baseCoordinates z) (baseCoordinates u))) →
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
  let P := ASDGeometry.Complement G
  dsimp only
  obtain ⟨W, b, A, hAchart, hW, F, T, r₀, hr, htube, hTF, htargetF, hzeroSource,
    hzeroF, hzeroTarget, hzeroT, hleft, hright, honzero, hball, hnative, s, hs, hsr,
    hinner, hclosedFull, hcore, D, hD, hcover, hopenF, hchange, hinverse, horient, hconn,
    hclosed, hsub, hcenter, hsmall, hoverlap, hend, _hang, hext⟩ :=
    OriginalPositiveSubtubeRetainsTheScalarConnectionAndBothEndLaws.positiveSubtubeRetainsTheScalarConnectionAndBothEndLaws d ν
  let H := F '' {x | q x ≤ (s / 2) ^ 2}
  obtain ⟨g, D', hmetric, hcharts, η, R, hη, hR, heval, heval'⟩ :=
    realizeFromTube d ν hν s hs b A D H hclosed hsub hcenter hsmall hoverlap hend
  obtain ⟨horient', hconn'⟩ :=
    OriginalHalfRadiusNormalConvention.halfRadiusNormalConvention d s b A D D' g
      (fun a => ⟨(hcharts a).1, (hcharts a).2.1, (hcharts a).2.2.1, (hcharts a).2.2.2.1⟩)
      horient hconn
  have htarget : ∀ a, (D' a).chart.target = (D a).chart.target ∩
      (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2} := by
    intro a
    exact (hcharts a).2.2.2.1
  obtain ⟨hopen, hc, hin, hbuf⟩ :=
    closedBuffer d s D D' H hclosed hsub hsmall htarget
  obtain ⟨hpos, heq⟩ :=
    halfTube d s D D' R htarget (fun a x hx hn => (heval a x hx hn).2)
  let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
  obtain ⟨hpoint, hoff⟩ := chartTrace d D
  obtain ⟨hT, hsurf, hpre, hpoint'⟩ :=
    ambientTube d s D' O R hmetric.2.1.1 heq
  let B := fun (a : Completion.Surface d) (y : Completion.Ambient d) =>
    y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      (surfaceChart d a).symm (T.symm y).proj ∈ W a
  let Q := fun y => q (T.symm y)
  have hfull : ∀ a, (D a).chart.target = {y | B a y ∧ Q y < s ^ 2} := by
    intro a
    rw [(hD a).2.1]
    ext y
    simp only [Set.mem_ofPred_eq, B, Q, q, and_assoc]
  have hcut : ∀ a, (D' a).chart.target = {y | B a y ∧ Q y < (s / 2) ^ 2} := by
    intro a
    exact restrictTarget s hs (B a) Q _ _ (D a).chart.symm (hfull a) (htarget a)
      (fun y hy => ((hD a).2.2.2.2 y hy).2.2.1)
  have hhalfCover := restrictCover s hs B Q (fun a => (D a).chart.target)
    (fun a => (D' a).chart.target) T.target hfull hcut hcover
  have hlt := (sq_lt_sq₀ (half_pos hs).le hs.le).mpr (half_lt_self hs)
  have hsubTarget : ∀ a, (D' a).chart.target ⊆ (D a).chart.target := by
    intro a y hy
    rw [htarget a] at hy
    exact hy.1
  refine ⟨⟨⟨g, D', b, A⟩, hmetric⟩, W, b, A, hAchart, hW, F, T, r₀, hr, htube, hTF, htargetF, hzeroSource,
    hzeroF, hzeroTarget, hzeroT, hleft, hright, honzero, hball, hnative, s, hs, hsr,
    hinner, hclosedFull, hcore, D, hD, hcover, hopenF, hchange, hclosed, hsub,
    hcenter, hsmall, g, D', horient', hconn', hmetric, ?_, hhalfCover, ?_, ?_, ?_, ?_,
    hcharts, η, R, hη, hR, heval, heval', hopen, hc, hin, hbuf, hpos, heq, ?_,
    hpoint, hT, hsurf, hpre, hpoint', ?_⟩
  · intro a
    obtain ⟨hf, hi, hsource, _⟩ := hcharts a
    obtain ⟨hsrc, _, _, hforward, hback⟩ := hD a
    refine ⟨?_, ?_, hmetric.2.1.1 a, ?_, ?_⟩
    · rw [hsource, hsrc]
      ext w
      change (baseCoordinates w ∈ W a ∧ normalRadius w < s) ∧ normalRadius w < s / 2 ↔
        baseCoordinates w ∈ W a ∧ normalRadius w < s / 2
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (half_lt_self hs)⟩, h.2⟩⟩
    · rw [hcut a]
      ext y
      simp only [Set.mem_ofPred_eq, B, Q, q, and_assoc]
    · intro w hw
      rw [hf w]
      rw [hsource] at hw
      exact hforward w hw.1
    · intro y hy
      rw [hi y]
      exact hback y (hsubTarget a hy)
  · ext y
    constructor
    · rintro ⟨hy, hr⟩
      exact ⟨T.symm y, hr, hright y hy⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : q x < (s / 2) ^ 2 := hx
      have hmem : F x ∈ {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} := by
        rw [hopenF]
        exact ⟨x, hx'.trans hlt, rfl⟩
      have hsource := hball x ((hx'.trans hlt).le.trans
        ((sq_le_sq₀ hs.le hr.le).mpr hsr))
      change F x ∈ T.target ∧ q (T.symm (F x)) < (s / 2) ^ 2
      refine ⟨hmem.1, ?_⟩
      rw [hleft x hsource]
      exact hx'
  · intro y hy hbase
    rw [hhalfCover] at hy
    change y ∈ T.target ∧ q (T.symm y) < (s / 2) ^ 2 at hy
    have hq := hy.2
    have ht := hcore (T.symm y) hbase (hq.trans hlt).le
    rw [hright y hy.1] at ht
    exact ht
  · intro a c x hx ht
    have hxD : x ∈ (D c).chart.source := by
      rw [(hcharts c).2.2.1] at hx
      exact hx.1
    have htD := hsubTarget a ht
    rw [(hcharts c).1 x] at htD
    obtain ⟨ha, hc', hb, hn⟩ := hchange a c x hxD htD
    have hf : (D' a).chart.symm ∘ (D' c).chart = (D a).chart.symm ∘ (D c).chart := by
      funext w
      simp only [Function.comp_apply, (hcharts c).1, (hcharts a).2.1]
    refine ⟨(D' a).chart.map_target ht, (D' a).chart.right_inv ht, ?_⟩
    rw [hf]
    have he := (hD c).2.2.2.1 x hxD
    have hbase := ((hD a).2.2.2.2 _ htD).1
    exact ⟨hbase.trans (congrArg (surfaceChart d a).symm he.2.2.1),
      hn.self_of_nhds, ha, hc', hb, hn⟩
  · intro a c y ha hc'
    rw [(hcharts a).2.1 y, (hcharts c).2.1 y]
    exact hinverse a c y (hsubTarget a ha) (hsubTarget c hc')
  · rw [← heq]
    intro q hq
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
    exact hbuf (Set.mem_iUnion.mpr ⟨a, ha⟩)
  · exact fun e χ ηe hχ hout hpull etaGlobal hGlobal hread =>
      hext e χ ηe hχ hout hpull etaGlobal (hoff etaGlobal hGlobal) hread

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
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  let P := ASDGeometry.Complement G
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
  ∃ r₀ : ℝ, 0 < r₀ ∧
    (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
    EqOn T F T.source ∧
    T.target = F '' T.source ∧
    range z ⊆ T.source ∧
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    range (Completion.surfaceMap d) ⊆ T.target ∧
    (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
    (∀ x ∈ T.source, T.symm (F x) = x) ∧
    (∀ y ∈ T.target, F (T.symm y) = y) ∧
    (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
    (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) ∧
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
    ∃ s : ℝ, 0 < s ∧ s ≤ r₀ ∧
      (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) ∧
      IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
        (∀ a : Completion.Surface d,
          (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
            ASDGeometry.normalRadius w < s} ∧
          (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
            (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
          Completion.surfaceMap d a ∈ (D a).chart.target ∧
          (∀ w ∈ (D a).chart.source,
            let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
            T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
            q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
            (T.symm ((D a).chart w)).proj = p ∧
            ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
          (∀ y ∈ (D a).chart.target,
            let x := T.symm y
            ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
            ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
            ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
            (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
        (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} ∧
        {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} ∧
        (∀ (a c : Completion.Surface d) (x : Model 4),
          x ∈ (D c).chart.source →
          (D c).chart x ∈ (D a).chart.target →
          let f := (D a).chart.symm ∘ (D c).chart
          let p := surfaceChart d c ∘ baseCoordinates
          baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
          p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
          (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
            normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y)))) ∧
        let H := F '' {x | q x ≤ (s / 2) ^ 2}
    IsClosed H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) ∧
    ∃ (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G),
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
        (∀ y ∈ (⋃ a, (D' a).chart.target),
          (projBase ∘ T.symm) y ∈ range (Completion.surfaceCore d) → h y < 1 / 2) ∧
        (∀ (a c : Completion.Surface d) (x : Model 4),
          x ∈ (D' c).chart.source →
          (D' c).chart x ∈ (D' a).chart.target →
          let f := (D' a).chart.symm ∘ (D' c).chart
          let p := surfaceChart d c ∘ baseCoordinates
          f x ∈ (D' a).chart.source ∧ (D' a).chart (f x) = (D' c).chart x ∧
          baseCoordinates (f x) = (surfaceChart d a).symm (p x) ∧
          ASDGeometry.normalProjection (f x) =
            normalCoordinates d a (p x) (normalVector d c (p x) (ASDGeometry.normalProjection x)) ∧
          baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
          p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
          (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
            normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y)))) ∧
    (∀ (a c : Completion.Surface d) (y : Completion.Ambient d),
      y ∈ (D' a).chart.target → y ∈ (D' c).chart.target →
      let w := (D' a).chart.symm y
      let u := (D' c).chart.symm y
      let p := surfaceChart d c (baseCoordinates u)
      (T.symm y).proj = p ∧
      surfaceChart d a (baseCoordinates w) = p ∧
      baseCoordinates w = (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection w =
        normalCoordinates d a p (normalVector d c p (ASDGeometry.normalProjection u)) ∧
      normalRadius w ^ 2 = normalRadius u ^ 2) ∧
      (∀ a : Completion.Surface d,
        (∀ z, (D' a).chart z = (D a).chart z) ∧
        (∀ y, (D' a).chart.symm y = (D a).chart.symm y) ∧
        (D' a).chart.source = (D a).chart.source ∩ {z | normalRadius z < s / 2} ∧
        (D' a).chart.target = (D a).chart.target ∩
          (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2} ∧
        (D' a).chart.target = (D a).chart.target ∩ (D a).chart.symm ⁻¹' (D' a).chart.source ∧
        (∀ z : Model 4, z 2 = 0 → z 3 = 0 →
          (z ∈ (D' a).chart.source ↔ z ∈ (D a).chart.source)) ∧
        (∀ x : Completion.Surface d,
          Completion.surfaceMap d x ∈ (D' a).chart.target ↔
            Completion.surfaceMap d x ∈ (D a).chart.target) ∧
        (∀ z ∈ (D' a).chart.source, z ∈ (D a).chart.source ∧ normalRadius z < s / 2) ∧
        ∀ (z : Model 4) (hz' : z ∈ (D' a).chart.source)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          normalChartPoint G (D' a) z hz' hn = normalChartPoint G (D a) z hz hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D' a) z hz' hn u : Model 4) =
              normalChartVector G (D a) z hz hn u) ∧
          (Bijective (normalChartVector G (D' a) z hz' hn) ↔
            Bijective (normalChartVector G (D a) z hz hn)) ∧
          (∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
              (u v : Model 4),
            B (normalChartPoint G (D' a) z hz' hn)
              (normalChartVector G (D' a) z hz' hn u)
              (normalChartVector G (D' a) z hz' hn v) =
            B (normalChartPoint G (D a) z hz hn)
              (normalChartVector G (D a) z hz hn u)
              (normalChartVector G (D a) z hz hn v)) ∧
          (∀ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (u : Model 4),
            η (normalChartPoint G (D' a) z hz' hn)
              (normalChartVector G (D' a) z hz' hn u) =
            η (normalChartPoint G (D a) z hz hn)
              (normalChartVector G (D a) z hz hn u)) ∧
          ∀ R : P → ℝ, R (normalChartPoint G (D' a) z hz' hn) =
            R (normalChartPoint G (D a) z hz hn)) ∧
      let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
      ∃ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
      IsOpen O ∧ IsClosed {q : P | q.val ∈ H} ∧
      {q : P | q.val ∈ H} ⊆ O ∧
      (⋃ a, (D' a).chart.target) ⊆ H ∧
      (∀ q ∈ O, 0 < R q) ∧
      (⋃ a, {q : P | q.val ∈ (D' a).chart.target}) =
        O ∩ {q | R q < s / 2} ∧
      O ∩ {q | R q < s / 2} ⊆ {q : P | q.val ∈ H} ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        normalChartPoint G (D a) x hx hn ∈ O) ∧
      let T := ⋃ a, (D' a).chart.target
      IsOpen T ∧ range (Completion.surfaceMap d) ⊆ T ∧
      {q : P | q.val ∈ T} = O ∩ {q | R q < s / 2} ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        normalChartPoint G (D' a) x hx hn ∈ O) ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (χ : ℝ → ℝ) (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ t, s ≤ t → χ t = 0) →
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
        ∀ η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          (∀ q, q ∉ O → η q = 0) →
          (∀ (a : Completion.Surface d) (z : Model 4)
            (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
            (u : Model 4),
            η (normalChartPoint G (D a) z hz hn) (normalChartVector G (D a) z hz hn u) =
              χ (normalRadius z) *
                (angularCoefficient z u + A a (baseCoordinates z) (baseCoordinates u))) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := metricHalfTubePreservesTheChartConnectionOnItsBase

end KnotHolonomy.ProofExecution20261113.OriginalMetricHalfTubePreservesTheChartConnectionOnItsBase
