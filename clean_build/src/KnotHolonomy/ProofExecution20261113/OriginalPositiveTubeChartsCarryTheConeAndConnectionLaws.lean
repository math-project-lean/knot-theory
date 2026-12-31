import KnotHolonomy.ProofExecution20261113.OriginalOneTubeHasExactConeAndAngularTransitionLaws
import KnotHolonomy.ProofExecution20261113.OriginalConeTransitionsAndPositiveSubtubesRetainTheConnection
import KnotHolonomy.ProofExecution20261113.OriginalAdaptedChartNormalConnectionCompatibility

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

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
open OriginalUniformRelativeTubeHasClosedSmallerImages
open OriginalAdaptedChartsRestrictToPrescribedBaseWindows
open OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
open ASDGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalAdaptedTubeTransitionsUseTheActualFrameChange
open CompletionMetricCompatibleNormalConnection
open OriginalConeTransitionsAndPositiveSubtubesRetainTheConnection
open OriginalAdaptedChartNormalConnectionCompatibility

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws

open private prescribedWindows compareWithIdentity from
  KnotHolonomy.ProofExecution20261113.OriginalOneTubeHasExactConeAndAngularTransitionLaws

-- The transition on the full source supplies the two germs needed on the axis.
-- The punctured chart comparison is only used later for the tensor.
set_option maxHeartbeats 900000 in
private theorem connectionFromTubeTransitions :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let conn := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (conn (F a 0) p)
  ∀ (W : Completion.Surface d → Set (Model 2))
    (D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G)
    (s : ℝ) (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) →
    (∀ a : Completion.Surface d,
      (D a).chart.source = {w | baseCoordinates w ∈ W a ∧ normalRadius w < s}) →
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ baseCoordinates
      (f x ∈ (D a).chart.source) ∧
      (D a).chart (f x) = (D c).chart x ∧
      ContDiffAt ℝ ∞ f x ∧
      baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
      p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) ∧
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          ∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) →
    ∀ (metric : ASDGeometry.Metric G)
      (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
      ASDNormalConventions.NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro W D s A hα hsource htransition
  have hbase : ∀ a, ∀ z ∈ (D a).chart.source, baseCoordinates z ∈ W a := by
    intro a z hz
    rw [hsource a] at hz
    exact hz.1
  have hover :
    ∀ (a c : Completion.Surface d) (z : Model 4),
      z ∈ (D c).chart.source →
      (D c).chart z ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ ASDGeometry.baseCoordinates
      ContDiffAt ℝ ∞ f z ∧
      p =ᶠ[𝓝 z] surfaceChart d a ∘ ASDGeometry.baseCoordinates ∘ f ∧
      ∀ᶠ y in 𝓝 z, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y)) := by
    intro a c z hz ht
    obtain ⟨_, _, hf, _, _, hp, hn, _, _⟩ := htransition a c z hz ht
    exact ⟨hf, hp, hn⟩
  exact (chartNormalConnection d W D A hα hbase hover).2

-- Choose the coefficients and the tube together. At each radius all three
-- conclusions use the charts obtained from the original base windows.
set_option maxHeartbeats 900000 in
theorem positive_tube_charts_carry_the_cone_and_connection_laws :
∀ {K : Representative} (d : ImmersedDisk K),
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
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ ν : ℕ,
    ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Circle × Completion.PositiveTime),
      let s := endSurface d e ∘ p
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      baseCoordinates (g x) ∈ W a →
      s =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) =
        angularCoefficient (g x) (R u) + A a (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (g x) (R u) (R v) =
        ((P u).2 * (P v).2 +
          tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) (p x).1 ^ 2 *
            tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
        radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
        normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v)) ∧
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
    ∀ s : ℝ, 0 < s → s ≤ r₀ →
      IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
        (∀ a : Completion.Surface d, ASDNormalConventions.PositiveNormalChartCondition G (D a)) ∧
        (∀ (metric : ASDGeometry.Metric G)
          (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
          ASDNormalConventions.NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩) ∧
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
        ∀ (a c : Completion.Surface d) (x : Model 4),
          ∀ hx : x ∈ (D c).chart.source,
          (D c).chart x ∈ (D a).chart.target →
          let f := (D a).chart.symm ∘ (D c).chart
          let p := surfaceChart d c ∘ baseCoordinates
          (f x ∈ (D a).chart.source) ∧
          (D a).chart (f x) = (D c).chart x ∧
          ContDiffAt ℝ ∞ f x ∧
          baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
          p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
          (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
            normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) ∧
          (∀ u : Model 4,
            (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
            mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
          ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
            ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
              normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
              (∀ u : Model 4,
                (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
                normalChartVector G (D c) x hx hn u) ∧
              let L := fderiv ℝ f x
              normalRadius (f x) = normalRadius x ∧
              (∀ u, radialCoefficient (f x) (L u) = radialCoefficient x u) ∧
              (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
                angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
              ∀ (ν : ℕ) (u v : Model 4), coneTensor ν (b a) (A a) (f x) (L u) (L v) =
                coneTensor ν (b c) (A c) x u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  obtain ⟨W, b, A, hα, hW, hcone, F, T, r₀, _, hr, hend, heq, htarget,
    hz, haxis, himage, hinv, hleft, hright, hpre, hsource, hnative, hsmall⟩ :=
    cone_transitions_and_positive_subtubes_retain_the_connection d
  refine ⟨W, b, A, hW, fun ν => (hcone ν).2, F, T, r₀, hr, hend,
    heq, htarget, hz, haxis, himage, hinv, hleft, hright, hpre,
    hsource, hnative, ?_⟩
  intro s hs hsr
  obtain ⟨hclosed, hcore, hcharts⟩ := hsmall s hs hsr
  have hw := prescribedWindows d W A hW
  obtain ⟨D, hD, hframe, hcover, hopen⟩ := hcharts W hw
  have htransition :=
    adapted_tube_transitions_use_the_actual_frame_change d T W s D hw hD
  have hpos : ∀ a : Completion.Surface d,
      ASDNormalConventions.PositiveNormalChartCondition G (D a) :=
    fun a => (hframe a).1
  have hconnection :
      ∀ (metric : ASDGeometry.Metric G)
        (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
        ASDNormalConventions.NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩ :=
    connectionFromTubeTransitions d W D s A hα (fun a => (hD a).1) htransition
  refine ⟨hclosed, hcore, D, hpos, hconnection,
    hD, hcover, hopen, ?_⟩
  intro a c x hx ht
  obtain ⟨hy, he, hf, ha, hc, hp, hn, hd, hcomp⟩ :=
    htransition a c x hx ht
  refine ⟨hy, he, hf, ha, hc, hp, hn, hd, ?_⟩
  intro hxne
  obtain ⟨hy', hm, hpoint, hvec⟩ := hcomp hxne
  refine ⟨hy', hm, hpoint, hvec, ?_⟩
  exact compareWithIdentity d W b A (fun ν => (hcone ν).1) a c x
    ((D a).chart.symm ∘ (D c).chart) (surfaceChart d c ∘ baseCoordinates)
    hf ha hc hp Filter.EventuallyEq.rfl hn hxne

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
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
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ ν : ℕ,
    ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Circle × Completion.PositiveTime),
      let s := endSurface d e ∘ p
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      baseCoordinates (g x) ∈ W a →
      s =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) =
        angularCoefficient (g x) (R u) + A a (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (g x) (R u) (R v) =
        ((P u).2 * (P v).2 +
          tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) (p x).1 ^ 2 *
            tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
        radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
        normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v)) ∧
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
    ∀ s : ℝ, 0 < s → s ≤ r₀ →
      IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
        (∀ a : Completion.Surface d, ASDNormalConventions.PositiveNormalChartCondition G (D a)) ∧
        (∀ (metric : ASDGeometry.Metric G)
          (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
          ASDNormalConventions.NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩) ∧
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
        ∀ (a c : Completion.Surface d) (x : Model 4),
          ∀ hx : x ∈ (D c).chart.source,
          (D c).chart x ∈ (D a).chart.target →
          let f := (D a).chart.symm ∘ (D c).chart
          let p := surfaceChart d c ∘ baseCoordinates
          (f x ∈ (D a).chart.source) ∧
          (D a).chart (f x) = (D c).chart x ∧
          ContDiffAt ℝ ∞ f x ∧
          baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
          p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
          (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
            normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) ∧
          (∀ u : Model 4,
            (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
            mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
          ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
            ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
              normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
              (∀ u : Model 4,
                (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
                normalChartVector G (D c) x hx hn u) ∧
              let L := fderiv ℝ f x
              normalRadius (f x) = normalRadius x ∧
              (∀ u, radialCoefficient (f x) (L u) = radialCoefficient x u) ∧
              (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
                angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
              ∀ (ν : ℕ) (u v : Model 4), coneTensor ν (b a) (A a) (f x) (L u) (L v) =
                coneTensor ν (b c) (A c) x u v := positive_tube_charts_carry_the_cone_and_connection_laws

end KnotHolonomy.ProofExecution20261113.OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws
