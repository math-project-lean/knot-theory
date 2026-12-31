import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularFormVanishesOutsideTheAdaptedChartUnion
import KnotHolonomy.ProofExecution20261113.OriginalNormalChartReadsTheNativeAngularFormAboveHalf
import KnotHolonomy.ProofExecution20261113.OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws
import KnotHolonomy.ProofExecution20261113.OriginalOneClosedSubtubeFitsBothActualEndMetrics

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
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf
open OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws

open OriginalNativeAngularFormVanishesOutsideTheAdaptedChartUnion
open OriginalNormalChartReadsTheNativeAngularFormAboveHalf

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSubtubeFitsBothMetricsAndAngularForms

open private commonRadius coveredHalfTube readCharts imageOfSmallCoordinates from
  KnotHolonomy.ProofExecution20261113.OriginalOneClosedSubtubeFitsBothActualEndMetrics

-- Use the same inverse image for inclusion in the closed half tube
-- and for the comparison with each native end.
set_option maxHeartbeats 2400000 in
private theorem halfTubeEndValuesAndCharts :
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
  let P := ASDGeometry.Complement G
  ∀ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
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
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v)) →
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ), 0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (endKnot (K := K) e)) →
    (∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (endKnot (K := K) e) →
      F ⟨endSurface d e p, endNormalFrame d e p v⟩ = endDiskMap d e p v) →
    (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
      q x ≤ s ^ 2 → h (F x) < 1 / 2) →
    ∀ D : Completion.Surface d → AdaptedNormalChart G,
    (∀ (a : Completion.Surface d) (u : Model 4), u ∈ (D a).chart.source →
      let p := surfaceChart d a (baseCoordinates u)
      baseCoordinates u ∈ W a ∧
      (D a).chart u ∈ T.target ∧
      q (T.symm ((D a).chart u)) < s ^ 2 ∧
      T.symm ((D a).chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩ ∧
      q (T.symm ((D a).chart u)) = normalRadius u ^ 2) →
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ F '' {x | q x ≤ (s / 2) ^ 2}) ∧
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
    ∀ a : Completion.Surface d,
        ∀ u ∈ (D a).chart.source,
          let p := surfaceChart d a (baseCoordinates u)
          baseCoordinates u ∈ W a ∧ (D a).chart u ∈ T.target ∧
          q (T.symm ((D a).chart u)) < s ^ 2 ∧
          T.symm ((D a).chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩ := by
  intro K d ν
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro W b A htransition F T r₀ s hs hsr htube hinner hright hdisks hcore D hread
  refine ⟨?_, ?_⟩
  · intro a
    apply imageOfSmallCoordinates d F T s (D a) hright
    intro z hz
    obtain ⟨_, ht, _, _, hq⟩ := hread a z hz
    exact ⟨ht, hq⟩
  · have hchart : ∀ a : Completion.Surface d,
        ∀ u ∈ (D a).chart.source,
          let p := surfaceChart d a (baseCoordinates u)
          baseCoordinates u ∈ W a ∧ (D a).chart u ∈ T.target ∧
          q (T.symm ((D a).chart u)) < s ^ 2 ∧
          T.symm ((D a).chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩ := by
      intro a u hu
      obtain ⟨hw, ht, hradius, hv, _⟩ := hread a u hu
      exact ⟨hw, ht, hradius, hv⟩
    refine ⟨?_, hchart⟩
    intro a e
    exact tube_and_end_bilinear_forms_agree_above_half d ν W b A htransition
      F T r₀ s hs hsr htube hinner hright hdisks hcore a e (D a) (hchart a)

-- Transport the covector together with its argument along equality of
-- the complement points. The vector equality lives in the common model.
set_option maxHeartbeats 900000 in
private theorem sameEvaluation {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d)
    (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (q q' : ASDGeometry.Complement G) (he : q = q')
    (u : TangentSpace (𝓡 4) q) (u' : TangentSpace (𝓡 4) q')
    (hu : (u : Model 4) = u') :
    η q' u' = η q u := by
  subst q'
  have hv : u = u' := hu
  rw [hv]

-- The chart formula controls the whole tangent space at the end:
-- choose the preimage of the given tangent under the very same DY.
set_option maxHeartbeats 1200000 in
private theorem evaluateEveryEndVector
    {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    let G := CompletionGeometryAssembly.geometryData d
    let k := ASDGeometry.endKnot (K := K) e
    ∀ (C : AdaptedNormalChart G) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
      (DY : Model 4 →L[ℝ] TangentSpace Completion.ambientEndModel p)
      (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (ηe : ∀ q : KnotHolonomy.Family.KnotComplement.Complement k,
        TangentSpace (𝓡 3) q →L[ℝ] ℝ)
      (value : Model 4 → ℝ),
      Surjective DY →
      normalChartPoint G C z hz hn = endPoint G e p hp →
      (∀ u, normalChartVector G C z hz hn u = endVector G e p hp (DY u)) →
      (∀ u, η (normalChartPoint G C z hz hn) (normalChartVector G C z hz hn u) = value u) →
      (∀ u, ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp (DY u)) = value u) →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro G k C z hz hn p hp DY η ηe value hsurj hpoint hvector hη he v
  obtain ⟨u, rfl⟩ := hsurj v
  have hmove := sameEvaluation G η (normalChartPoint G C z hz hn) (endPoint G e p hp)
    hpoint (normalChartVector G C z hz hn u) (endVector G e p hp (DY u)) (hvector u)
  exact hmove.trans ((hη u).trans (he u).symm)

-- Only closedness is used at the smaller radius. The witnesses D, A
-- and their compatibility all come from the single call at radius s.
set_option maxHeartbeats 2400000 in
theorem onePositiveSubtubeFitsBothMetricsAndAngularForms :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∃ s : ℝ, 0 < s ∧
  ∃ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d)),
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
  obtain ⟨W, b, A, hW, htransition, F, T, r₀, hr, htube, _, _, _, _, _, _, _,
    hright, _, _, hnative, hsmall⟩ :=
    positive_tube_charts_carry_the_cone_and_connection_laws d
  obtain ⟨s, hs, hsr, hinner⟩ := commonRadius K r₀ hr
  obtain ⟨_, hcore, D, hpos, hconn, hD, hcover, hopen, hoverlap⟩ :=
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
  refine ⟨s, hs, b, A, D, H, hpos, hconn, hH, hsub, ?_, hinclusion, ?_, hend, hang, ?_⟩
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

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∃ s : ℝ, 0 < s ∧
  ∃ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d)),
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
              ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := onePositiveSubtubeFitsBothMetricsAndAngularForms

end KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSubtubeFitsBothMetricsAndAngularForms
