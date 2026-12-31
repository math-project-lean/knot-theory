import KnotHolonomy.ProofExecution20261113.OriginalNormalProjectionRetractsEverySmallerMetricTube
import KnotHolonomy.ProofExecution20261113.OriginalMetricHalfTubeRetainsTheSameNormalInverse
import KnotHolonomy.ProofExecution20261113.OriginalHighTubePointsReadTheirNativeEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalSmallNativeTubeLiesInTheAdaptedChartUnion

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

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricTubeRetractionReadsTheNativeEndCenter

open private diskWitness readSide readProduct from
  KnotHolonomy.ProofExecution20261113.OriginalHighTubePointsReadTheirNativeEndCoordinates

private theorem centerValue {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (u : Circle) (t : Completion.PositiveTime) :
    Completion.surfaceMap d (endSurface d e (u, t)) =
      openEndMap (d := d) e (ASDGeometry.endKnot (K := K) e u, t) := by
  rw [← endDiskMap_zero]
  simp only [endDiskMap, tubeMap_zero]

-- The disk witness is taken before the complement is formed. This
-- allows the spatial point to lie on the knot itself.
private theorem nativeCenter :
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
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ) (D' : Completion.Surface d → AdaptedNormalChart G),
    0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) →
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) →
    (⋃ t, (D' t).chart.target) = F '' {x | q x < (s / 2) ^ 2} →
    let P : Completion.Ambient d → Completion.Ambient d :=
      fun y => Completion.surfaceMap d (T.symm y).proj
    let O := fun a : ℝ => {y | y ∈ T.target ∧ q (T.symm y) < a ^ 2}
    ∀ a : ℝ, 0 < a → a < s / 2 →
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
            P y = openEndMap (d := d) e (k w.1, p.2)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r₀ s D' hs hsr htube hright hnative hcore hcover a ha has e p ht
  let k := ASDGeometry.endKnot (K := K) e
  let y := openEndMap (d := d) e p
  let O := {u | u ∈ T.target ∧ q (T.symm u) < a ^ 2}
  have ha' : a < s := has.trans (half_lt_self hs)
  have har : a < tubeRadius k := (ha'.trans_le hsr).trans (htube e)
  have hsq := (sq_lt_sq₀ ha.le hs.le).mpr ha'
  have hhigh : 1 / 2 < p.2.val := (by norm_num : (1 : ℝ) / 2 < 1).trans ht
  have hdisks : ∀ (b : Bool) (t : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) b) →
      F ⟨endSurface d b t, endNormalFrame d b t v⟩ = endDiskMap d b t v :=
    fun b t v hv => (hnative b t v hv).2.1
  have hheight : y ∈ O → 1 / 2 < actualCompletedHeight d (F (T.symm y)) := by
    intro hy
    rw [hright y hy.1]
    exact hhigh.trans_eq (actualCompletedHeight_openEnd d e p).symm
  have hwitness : y ∈ O →
      ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1 ∧
        T.symm y = ⟨endSurface d e (w.1, p.2), endNormalFrame d e (w.1, p.2) w.2⟩ ∧
        q (T.symm y) = ‖w.2‖ ^ 2 := by
    intro hy
    obtain ⟨b, t, v, _, hd, hx, hq⟩ :=
      diskWitness d F r₀ s hs hsr htube hdisks hcore (T.symm y)
        (hheight hy) (hy.2.trans hsq)
    have he : endDiskMap d b t v = openEndMap (d := d) e p :=
      hd.symm.trans (hright y hy.1)
    have hb := readSide d b e (tubeMap (ASDGeometry.endKnot (K := K) b) (t.1, v), t.2) p he
    subst b
    obtain ⟨hm, htime⟩ := readProduct d e t v p he
    have hv : ‖v‖ < a := (sq_lt_sq₀ (norm_nonneg v) ha.le).mp (hq.symm.trans_lt hy.2)
    have hpair : (t.1, p.2) = t := Prod.ext rfl htime.symm
    exact ⟨(t.1, v), hv, hm, hx.trans (congrArg (fun u : Circle × Completion.PositiveTime =>
      (⟨endSurface d e u, endNormalFrame d e u v⟩ : NormalTotal d)) hpair.symm), hq⟩
  have hreverse : ∀ w : Source, ‖w.2‖ < a → tubeMap k w = p.1 → y ∈ O := by
    intro w hv hm
    have hd : endDiskMap d e (w.1, p.2) w.2 = y :=
      congrArg (openEndMap (d := d) e) (Prod.ext hm rfl)
    obtain ⟨_, _, htar, hinv, _⟩ := hnative e (w.1, p.2) w.2 (hv.trans har)
    obtain ⟨_, _, _, _, _, _, _, hnorm, _⟩ :=
      relative_normal_metric_gives_a_smooth_squared_radius d
    have htarg : y ∈ T.target := hd ▸ htar
    have hq : q (T.symm y) = ‖w.2‖ ^ 2 :=
      (congrArg q ((congrArg T.symm hd.symm).trans hinv)).trans (hnorm e (w.1, p.2) w.2)
    exact ⟨htarg, hq.trans_lt ((sq_lt_sq₀ (norm_nonneg w.2) ha.le).mpr hv)⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hy
      obtain ⟨w, hv, hm, _⟩ := hwitness hy
      exact ⟨w, hv, hm⟩
    · rintro ⟨w, hv, hm⟩
      exact hreverse w hv hm
  · intro hy
    obtain ⟨w, hv, hm, hx, hq⟩ := hwitness hy
    have hd : w ∈ (tubeDomainOpen k : Set Source) := hv.trans har
    have hproj : (T.symm y).proj = endSurface d e (w.1, p.2) :=
      congrArg (TotalSpace.proj : NormalTotal d → Completion.Surface d) hx
    refine ⟨?_, w, hd, hv, hm, ?_, hx, hq, hproj, ?_⟩
    · intro hc
      exact (not_lt_of_ge (hheight hy).le) (hcore (T.symm y) hc (hy.2.trans hsq).le)
    · intro u hu he
      exact tubeMap_injOn k hu hd (he.trans hm.symm)
    · exact (congrArg (Completion.surfaceMap d) hproj).trans (centerValue d e w.1 p.2)
  · intro hp
    let c := endBoundaryPoint G e p hp
    let w := tubeInverse k c
    have hforward := high_tube_points_read_their_native_end_coordinates d F T
      r₀ s hs hsr htube hright hdisks hcore e p hhigh hp
    have hback := (smallNativeTubeLiesInTheAdaptedChartUnion d F T r₀ (s / 2)
      D' (half_pos hs) ((half_lt_self hs).le.trans hsr) htube hnative hcover e p hp).2
    have hread : y ∈ O → c ∈ puncturedTube k ∧ ‖w.2‖ < a := by
      intro hy
      obtain ⟨hc, _, _, _, hq⟩ := hforward hy.1 (hy.2.trans hsq)
      exact ⟨hc, (sq_lt_sq₀ (norm_nonneg w.2) ha.le).mp (hq.symm.trans_lt hy.2)⟩
    refine ⟨⟨hread, ?_⟩, ?_⟩
    · rintro ⟨hc, hv⟩
      exact hreverse w hv (tubeInverse_right_inv k hc)
    · intro hy
      obtain ⟨hc, hv⟩ := hread hy
      obtain ⟨_, _, hm, hx, hq⟩ := hforward hy.1 (hy.2.trans hsq)
      obtain ⟨_, hlift, _, _, _, _, hproj, _, hpos, _⟩ := hback hc (hv.trans has)
      exact ⟨hlift, hm, hx, hq, hpos,
        (congrArg (Completion.surfaceMap d) hproj).trans (centerValue d e w.1 p.2)⟩

theorem metricTubeRetractionReadsTheNativeEndCenter :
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
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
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
        (∀ y ∈ (⋃ a, (D' a).chart.target),
          (projBase ∘ T.symm) y ∈ range (Completion.surfaceCore d) → h y < 1 / 2) ∧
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
    ∀ a : ℝ, 0 < a → a < s / 2 →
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
            P y = openEndMap (d := d) e (k w.1, p.2)) := by
  intro K d ν hν
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  obtain ⟨hgoal, W, b, A, hW, F, T, r₀, hr, htube, hTF, htarget, hzeroSource,
    hzeroF, hzeroTarget, hzeroT, hleft, hright, honzero, hball, hnative, s, hs, hsr,
    hinner, hclosedFull, hcore, _D, _hD, _hcover, _hopenF, _hchange, _hclosed, _hsub,
    _hcenter, _hsmall, g, D', horient, hconn, hmetric, hcharts, hhalfCover, hhalfF,
    hhalfCore, _rest⟩ := metricHalfTubeRetainsTheSameNormalInverse d ν hν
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
  exact ⟨hgoal, W, b, A, hW, F, T, r₀, hr, htube, hTF, htarget, hzeroSource,
    hzeroF, hzeroTarget, hzeroT, hleft, hright, honzero, hball, hnative, s, hs, hsr,
    hinner, hclosedFull, hcore, g, D', horient, hconn, hmetric, hcharts, hhalfCover,
    hhalfF, hhalfCore, hprojection, hnativeCenter⟩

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
  let X := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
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
        (∀ y ∈ (⋃ a, (D' a).chart.target),
          (projBase ∘ T.symm) y ∈ range (Completion.surfaceCore d) → h y < 1 / 2) ∧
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
    ∀ a : ℝ, 0 < a → a < s / 2 →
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
            P y = openEndMap (d := d) e (k w.1, p.2)) := metricTubeRetractionReadsTheNativeEndCenter

end KnotHolonomy.ProofExecution20261113.OriginalMetricTubeRetractionReadsTheNativeEndCenter
