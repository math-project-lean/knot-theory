import KnotHolonomy.ProofExecution20261113.OriginalNativeEndInverseSuppliesSmoothTubeGerms
import KnotHolonomy.ProofExecution20261113.OriginalBothOpenEndsReadTheActualNativeAngularForm
import KnotHolonomy.ProofExecution20261113.OriginalNormalChartMeetsTheSameOpenEndTangents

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
open OriginalNativeEndInverseSuppliesSmoothTubeGerms
open OriginalBothOpenEndsReadTheActualNativeAngularForm
open OriginalNormalChartMeetsTheSameOpenEndTangents

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalChartReadsTheNativeAngularFormAboveHalf

-- In the transition law the chart on the right is the original
-- coordinate domain. This specializes both one-form components.
set_option maxHeartbeats 900000 in
private theorem angularCoordinates :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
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
    ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f : Model 4 → Model 4)
        (p : Model 4 → Circle × Completion.PositiveTime),
      DifferentiableAt ℝ f x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      baseCoordinates x ∈ W a →
      endSurface d e ∘ p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        (endNormalFrame d e (p y)).symm
          (normalVector d a (endSurface d e (p y)) (ASDGeometry.normalProjection y))) →
      ¬ (x 2 = 0 ∧ x 3 = 0) →
      let L := fderiv ℝ f x
      normalRadius (f x) = normalRadius x ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient x u) ∧
      ∀ u, angularCoefficient (f x) (L u) =
        angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u) := by
  intro K d ν
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro W b A htransition a e x f p hf hp hbase hsurface hframe hn
  have hi : DifferentiableAt ℝ (id : Model 4 → Model 4) x := differentiableAt_id
  have h := htransition ν a e x f id p hf hi hp hbase hsurface hframe hn
  refine ⟨h.1, ?_, ?_⟩
  · intro u
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using h.2.1 u
  · intro u
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using h.2.2.1 u

-- The vanishing assertion concerns the full spatial covector. Its
-- proof uses the native pullback even if the cutoff is not smooth.
set_option maxHeartbeats 900000 in
private theorem readInChart
    (k : Representative)
    (χ : ℝ → ℝ)
    (η : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (q : KnotHolonomy.Family.KnotComplement.Complement k)
    (V : Model 4 → TangentSpace (𝓡 3) q)
    (z w : Model 4) (L : Model 4 →L[ℝ] Model 4)
    (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (hr : normalRadius w = normalRadius z)
    (ha : ∀ u, angularCoefficient w (L u) =
      angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u))
    (hnorm : ‖(tubeInverse k q).2‖ = normalRadius w)
    (hpos : 0 < normalRadius w)
    (hzero : χ (normalRadius w) = 0 → η q = 0)
    (hval : ∀ u, η q (V u) = χ (normalRadius w) * angularCoefficient w (L u)) :
    ‖(tubeInverse k q).2‖ = normalRadius z ∧
    0 < normalRadius z ∧
    (χ (normalRadius z) = 0 → η q = 0) ∧
    ∀ u, η q (V u) = χ (normalRadius z) *
      (angularCoefficient z u + A (baseCoordinates z) (baseCoordinates u)) := by
  refine ⟨hnorm.trans hr, hr ▸ hpos, ?_, ?_⟩
  · intro hz
    exact hzero ((congrArg χ hr).trans hz)
  · intro u
    rw [hval u, hr, ha u]

-- Keep the bound for the metric patch on this same inverse image.
set_option maxHeartbeats 900000 in
private theorem patchBounds (k : Representative) (v : Model 2)
    (s r₀ : ℝ) (hv : ‖v‖ < s) (hsr : s ≤ r₀)
    (htube : r₀ < tubeRadius k) (hinner : s ≤ innerRadius k) :
    ‖v‖ < tubeRadius k ∧ ‖v‖ ≤ innerRadius k := by
  have hsmall : ‖v‖ < r₀ := lt_of_lt_of_le hv hsr
  exact ⟨lt_trans hsmall htube, hv.le.trans hinner⟩

-- Use one change of coordinates for every tangent at the given point.
set_option maxHeartbeats 2400000 in
theorem normalChartReadsNativeAngularForm :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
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
    ∀ (a : Completion.Surface d) (e : Bool) (C : AdaptedNormalChart G),
      (∀ u ∈ C.chart.source,
        let p := surfaceChart d a (baseCoordinates u)
        baseCoordinates u ∈ W a ∧ C.chart u ∈ T.target ∧ q (T.symm (C.chart u)) < s ^ 2 ∧
        T.symm (C.chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩) →
      let k := ASDGeometry.endKnot (K := K) e
      ∀ (χ : ℝ → ℝ) (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
        TangentSpace (𝓡 3) q →L[ℝ] ℝ),
      (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
        nativeTubeOneFormPullback k ηe p v =
          χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        C.chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∃ (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
          (DY : Model 4 →L[ℝ] TangentSpace Completion.ambientEndModel p),
          Bijective DY ∧
          normalChartPoint G C z hz hn = endPoint G e p hp ∧
          (∀ u : Model 4, normalChartVector G C z hz hn u =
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
              (angularCoefficient z u + A a (baseCoordinates z) (baseCoordinates u)) := by
  intro K d ν
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro W b A htransition F T r₀ s hs hsr htube hinner hright hdisks hcore
    a e C hchart χ ηe hpull z hz hn y hy hhigh
  obtain ⟨Y, hY, hyz, hgerm, havoid, hbij, hpoint, hvector⟩ :=
    normalChartEndTransition d e C z hz hn y hy
  have hdY : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z :=
    hY.mdifferentiableAt (by simp)
  have htime : 1 / 2 < (Y z).2.val := by
    rw [hyz]
    exact hhigh
  obtain ⟨p, f, hp, hf, hsplit, hnorm, hsurface, hframe⟩ :=
    native_end_inverse_supplies_smooth_tube_germs d F T r₀ s hs hsr htube hright
      hdisks hcore a e C z Y hz hn hdY htime hgerm (fun u hu => (hchart u hu).2)
  have hbase : baseCoordinates z ∈ W a := (hchart z hz).1
  obtain ⟨hrad, _, hang⟩ := angularCoordinates d ν W b A htransition a e z f p hf hp
    hbase hsurface hframe hn
  let k := ASDGeometry.endKnot (K := K) e
  obtain ⟨hr, hi⟩ := patchBounds k (ASDGeometry.normalProjection (f z))
    s r₀ hnorm hsr (htube e) (hinner e)
  obtain ⟨ht, hcoords, hlen, hpos, hzero, heval⟩ :=
    actualOpenEndAngularEvaluation d e z Y p f χ ηe hpull hdY hp hf hsplit havoid hr
  let DY := (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  let q := endBoundaryPoint G e (Y z) havoid
  let V := fun u => endSpatialVector G e (Y z) havoid (DY u)
  have hread := readInChart k χ ηe q V z (f z) (fderiv ℝ f z) (A a)
    hrad hang hlen hpos hzero heval
  have hsize : ‖ASDGeometry.normalProjection (f z)‖ = normalRadius z := by
    have hv : (tubeInverse k q).2 = ASDGeometry.normalProjection (f z) :=
      congrArg Prod.snd hcoords
    exact (congrArg norm hv).symm.trans hread.1
  subst y
  exact ⟨havoid, DY, hbij, hpoint, hvector, ht, hsize ▸ hnorm, hsize ▸ hi, hread⟩

end KnotHolonomy.ProofExecution20261113.OriginalNormalChartReadsTheNativeAngularFormAboveHalf
