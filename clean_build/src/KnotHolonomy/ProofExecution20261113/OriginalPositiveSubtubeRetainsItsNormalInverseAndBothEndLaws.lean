import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularFormVanishesOutsideTheAdaptedChartUnion
import KnotHolonomy.ProofExecution20261113.OriginalNormalChartReadsTheNativeAngularFormAboveHalf
import KnotHolonomy.ProofExecution20261113.OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws
import KnotHolonomy.ProofExecution20261113.OriginalOneClosedSubtubeFitsBothActualEndMetrics
import KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSubtubeFitsBothMetricsAndAngularForms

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveSubtubeRetainsItsNormalInverseAndBothEndLaws

open private commonRadius coveredHalfTube readCharts from
  KnotHolonomy.ProofExecution20261113.OriginalOneClosedSubtubeFitsBothActualEndMetrics
open private halfTubeEndValuesAndCharts evaluateEveryEndVector from
  KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSubtubeFitsBothMetricsAndAngularForms

-- A point in two targets has one base point. The normalized coordinates
-- at that point are read off from the very same vector of the total space.
set_option maxHeartbeats 2400000 in
private theorem inverseOnOverlap :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ a : Completion.Surface d,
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
            (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) →
    (∀ (a c : Completion.Surface d) (x : Model 4),
      x ∈ (D c).chart.source →
      (D c).chart x ∈ (D a).chart.target →
      let p := surfaceChart d c (baseCoordinates x)
      ASDGeometry.normalProjection ((D a).chart.symm ((D c).chart x)) =
        normalCoordinates d a p (normalVector d c p (ASDGeometry.normalProjection x))) →
    ∀ (a c : Completion.Surface d) (y : Completion.Ambient d),
      y ∈ (D a).chart.target → y ∈ (D c).chart.target →
      let w := (D a).chart.symm y
      let u := (D c).chart.symm y
      let p := surfaceChart d c (baseCoordinates u)
      (T.symm y).proj = p ∧
      surfaceChart d a (baseCoordinates w) = p ∧
      baseCoordinates w = (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection w =
        normalCoordinates d a p (normalVector d c p (ASDGeometry.normalProjection u)) ∧
      normalRadius w ^ 2 = normalRadius u ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro T D hD hchange a c y ha hc
  have hf := (hD c).1 _ ((D c).chart.map_target hc)
  rw [(D c).chart.right_inv hc] at hf
  have hg := (hD a).1 _ ((D a).chart.map_target ha)
  rw [(D a).chart.right_inv ha] at hg
  obtain ⟨hb, _, hr, _⟩ := (hD a).2 y ha
  refine ⟨hf.2.2.1, hg.2.2.1.symm.trans hf.2.2.1, ?_, ?_, hr.trans hf.2.1⟩
  · exact hb.trans (congrArg (surfaceChart d a).symm hf.2.2.1)
  · have ht : (D c).chart ((D c).chart.symm y) ∈ (D a).chart.target := by
      rw [(D c).chart.right_inv hc]
      exact ha
    have hn := hchange a c ((D c).chart.symm y) ((D c).chart.map_target hc) ht
    rw [(D c).chart.right_inv hc] at hn
    exact hn

-- Choose the radius once and keep the whole chart calculation alongside
-- the two end comparisons. Only the closed buffer uses a smaller radius.
set_option maxHeartbeats 6500000 in
theorem positiveSubtubeRetainsItsNormalInverseAndBothEndLaws :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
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
    (∀ (a c : Completion.Surface d) (y : Completion.Ambient d),
      y ∈ (D a).chart.target → y ∈ (D c).chart.target →
      let w := (D a).chart.symm y
      let u := (D c).chart.symm y
      let p := surfaceChart d c (baseCoordinates u)
      (T.symm y).proj = p ∧
      surfaceChart d a (baseCoordinates w) = p ∧
      baseCoordinates w = (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection w =
        normalCoordinates d a p (normalVector d c p (ASDGeometry.normalProjection u)) ∧
      normalRadius w ^ 2 = normalRadius u ^ 2) ∧
    (∀ a : Completion.Surface d, ASDNormalConventions.PositiveNormalChartCondition G (D a)) ∧
    (∀ (metric : ASDGeometry.Metric G)
      (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
      ASDNormalConventions.NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩) ∧
    IsClosed H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) ∧
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      (f x ∈ (D a).chart.source) ∧
      (D a).chart (f x) = (D c).chart x ∧
      ContDiffAt ℝ ∞ f x ∧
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
          ∀ (n : ℕ) (u v : Model 4), coneTensor n (b a) (A a) (f x) (L u) (L v) =
            coneTensor n (b c) (A c) x u v) ∧
    (∀ (a : Completion.Surface d) (e : Bool)
      (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        (D a).chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u) (normalChartVector G (D a) z hz hn v) =
            coneTensor ν (b a) (A a) z u v) ∧
    (∀ (a : Completion.Surface d) (e : Bool),
      let k := ASDGeometry.endKnot (K := K) e
      ∀ (χ : ℝ → ℝ) (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
        TangentSpace (𝓡 3) q →L[ℝ] ℝ),
      (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
        nativeTubeOneFormPullback k ηe p v =
          χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
      ∀ (z : Model 4) (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        (D a).chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∃ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
          (DY : Model 4 →L[ℝ] TangentSpace Completion.ambientEndModel p),
          Bijective DY ∧
          normalChartPoint G (D a) z hz hn = endPoint G e p hp ∧
          (∀ u : Model 4, normalChartVector G (D a) z hz hn u =
            endVector G e p hp (DY u)) ∧
          let q := endBoundaryPoint G e p hp
          q ∈ puncturedTube k ∧
          normalRadius z < s ∧
          normalRadius z ≤ innerRadius k ∧
          ‖(tubeInverse k q).2‖ = normalRadius z ∧
          0 < normalRadius z ∧
          (χ (normalRadius z) = 0 → ηe q = 0) ∧
          ∀ u, ηe q (endSpatialVector G e p hp (DY u)) =
            χ (normalRadius z) *
              (angularCoefficient z u + A a (baseCoordinates z) (baseCoordinates u))) ∧
    ∀ e : Bool,
      let k := ASDGeometry.endKnot (K := K) e
      let O : Set (ASDGeometry.Complement G) := {q | q.val ∈ (⋃ a, (D a).chart.target)}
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
  intro K d ν
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  obtain ⟨W, b, A, hW, htransition, F, T, r₀, hr, htube, hTF, htargetF, hzeroSource,
    hzeroF, hzeroTarget, hzeroT, hleft, hright, honzero, hball, hnative, hsmall⟩ :=
    positive_tube_charts_carry_the_cone_and_connection_laws d
  obtain ⟨s, hs, hsr, hinner⟩ := commonRadius K r₀ hr
  obtain ⟨hclosedFull, hcore, D, hpos, hconn, hD, hcover, hopen, hoverlap⟩ :=
    hsmall s hs hsr
  have hhalf : 0 < s / 2 := half_pos hs
  have hhalfr : s / 2 ≤ r₀ := (half_lt_self hs).le.trans hsr
  let H := F '' {x | q x ≤ (s / 2) ^ 2}
  have hclosed : IsClosed H := (hsmall (s / 2) hhalf hhalfr).1
  obtain ⟨hH, hsub⟩ :=
    coveredHalfTube d F T s D hs hclosed hcover hopen
  have hread := readCharts d T s W D hD
  have hdisks :
      ∀ (j : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (endKnot (K := K) j) →
        F ⟨endSurface d j p, endNormalFrame d j p v⟩ = endDiskMap d j p v := by
    intro j p v hv
    exact (hnative j p v hv).2.1
  obtain ⟨hinclusion, hend, hchart⟩ :=
    halfTubeEndValuesAndCharts d ν W b A htransition F T r₀ s hs hsr htube hinner
      hright hdisks hcore D hread
  have hang := fun (a : Completion.Surface d) (e : Bool) =>
    normalChartReadsNativeAngularForm d ν W b A htransition
      F T r₀ s hs hsr htube hinner hright hdisks hcore a e (D a) (hchart a)
  refine ⟨W, b, A, hW, F, T, r₀, hr, htube, hTF, htargetF, hzeroSource,
    hzeroF, hzeroTarget, hzeroT, hleft, hright, honzero, hball, hnative, s, hs, hsr,
    hinner, hclosedFull, hcore, D, hD, hcover, hopen, ?_, ?_, hpos, hconn, hH, hsub, ?_, hinclusion, ?_, hend, hang, ?_⟩
  · intro a c x hx ht
    obtain ⟨_, _, _, ha, hc, hb, hn, _, _⟩ := hoverlap a c x hx ht
    exact ⟨ha, hc, hb, hn⟩
  · refine inverseOnOverlap d T D (fun a => (hD a).2.2.2) ?_
    intro a c x hx ht
    obtain ⟨_, _, _, _, _, _, hn, _, _⟩ := hoverlap a c x hx ht
    exact hn.self_of_nhds
  · intro a
    exact ⟨(hD a).2.2.1, (hW a).2.2.2⟩
  · intro a c x hx ht
    obtain ⟨hy, heq, hf, _, _, _, _, hderiv, hoff⟩ := hoverlap a c x hx ht
    exact ⟨hy, heq, hf, hderiv, hoff⟩
  · intro e χ ηe hχ hoff hpull η hglobal hη
    have hboth := nativeAngularFormVanishesOutsideTheAdaptedChartUnion
      d F T r₀ s D hs hsr htube hnative (hcover.trans hopen) e χ ηe hχ hoff hpull
    apply hboth.2 η hglobal
    intro a z hz hn p hp heq htime
    obtain ⟨_, DY, hbij, hpoint, hvector, _, _, _, _, _, _, hvalue⟩ :=
      hang a e χ ηe hpull z hz hn p heq htime
    exact evaluateEveryEndVector d e (D a) z hz hn p hp DY η ηe
      (fun u => χ (normalRadius z) *
        (angularCoefficient z u + A a (baseCoordinates z) (baseCoordinates u)))
      hbij.2 hpoint hvector (hη a z hz hn) hvalue

end KnotHolonomy.ProofExecution20261113.OriginalPositiveSubtubeRetainsItsNormalInverseAndBothEndLaws
