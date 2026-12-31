import KnotHolonomy.ProofExecution20261113.OriginalNativeEndInverseSuppliesSmoothTubeGerms
import KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndMetricHasTheExactTubeFormula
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
open ASDGeometry
open OriginalNativeEndInverseSuppliesSmoothTubeGerms
open OriginalActualOpenEndMetricHasTheExactTubeFormula
open OriginalNormalChartMeetsTheSameOpenEndTangents

namespace KnotHolonomy.ProofExecution20261113.OriginalTubeAndEndBilinearFormsAgreeAboveHalf

-- Equal tangent vectors in the common ambient model need not have
-- syntactically equal base points. Move the base of the form first.
set_option maxHeartbeats 900000 in
private theorem samePair {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d)
    (B : ∀ q : ASDGeometry.Complement G,
      TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (q q' : ASDGeometry.Complement G) (he : q = q')
    (u v : TangentSpace (𝓡 4) q) (u' v' : TangentSpace (𝓡 4) q')
    (hu : (u : Model 4) = u') (hv : (v : Model 4) = v') :
    B q u v = B q' u' v' := by
  subst q'
  have hu' : u = u' := hu
  have hv' : v = v' := hv
  rw [hu', hv']

-- In the original normal chart the second parameterization is id.
-- The base point, frame comparison and two coefficients all refer to
-- the same germ obtained from the native end inverse.
set_option maxHeartbeats 900000 in
private theorem originalCoordinates :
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
      let k := endKnot (K := K) e
      let L := fderiv ℝ f x
      let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      ∀ u v, coneTensor ν (b a) (A a) x u v =
        ((P u).2 * (P v).2 +
          tubeLongitudinalSpeed k (p x).1 ^ 2 *
            tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
        radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
        normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := by
  intro K d ν
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro W b A htransition a e x f p hf hp hbase hsurface hframe hn
  have hi : DifferentiableAt ℝ (id : Model 4 → Model 4) x := differentiableAt_id
  have h := htransition ν a e x f id p hf hi hp hbase hsurface hframe hn
  intro u v
  have hpair := h.2.2.2 u v
  simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using hpair

-- Evaluate the end form on the actual derivative of Y. Its two time
-- components and both spatial components come from that one derivative.
set_option maxHeartbeats 900000 in
private theorem endCoordinates :
∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (ν : ℕ)
    (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
    let G := CompletionGeometryAssembly.geometryData d
    let k := ASDGeometry.endKnot (K := K) e
    let P₀ := ASDGeometry.Complement G
    ∀ (B : ∀ q : P₀, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
    DifferentiableAt ℝ f x →
    Y =ᶠ[𝓝 x] (fun y => (tubeMap k ((p y).1, ASDGeometry.normalProjection (f y)), (p y).2)) →
    ∀ hp : openEndMap (d := d) e (Y x) ∉ range (Completion.surfaceMap d),
    ‖ASDGeometry.normalProjection (f x)‖ < tubeRadius k →
    ‖ASDGeometry.normalProjection (f x)‖ ≤ innerRadius k →
    let L := fderiv ℝ f x
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let DY := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    ∀ u v, B (endPoint G e (Y x) hp)
      (endVector G e (Y x) hp (DY u)) (endVector G e (Y x) hp (DY v)) =
      ((P u).2 * (P v).2 +
        tubeLongitudinalSpeed k (p x).1 ^ 2 *
          tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
      radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
      normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
        angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := by
  intro K d e ν x Y p f G k P₀ B hB hY hp hf he havoid hr hi L P DY u v
  have hmetric := actualOpenEndTubeFormula d e ν x Y p f hY hp hf he havoid hr hi
  exact (hB (Y x) havoid (DY u) (DY v)).trans (hmetric.2.2.2.2.2 u v)

-- The norm estimate is strict at s even when the chosen common
-- radius coincides with one of the inner radii. Only the weak bound
-- is needed for the region where the cutoff equals one.
set_option maxHeartbeats 900000 in
private theorem patchBounds (k : Representative) (v : Model 2)
    (s r₀ : ℝ) (hv : ‖v‖ < s) (hsr : s ≤ r₀)
    (htube : r₀ < tubeRadius k) (hinner : s ≤ innerRadius k) :
    ‖v‖ < tubeRadius k ∧ ‖v‖ ≤ innerRadius k := by
  have hsmall : ‖v‖ < r₀ := lt_of_lt_of_le hv hsr
  exact ⟨lt_trans hsmall htube, hv.le.trans hinner⟩

-- All three changes of coordinates are used on the same chart.
-- The strict bound on the recovered normal coordinate places it in
-- the unmodified part of the patched metric for either end.
set_option maxHeartbeats 900000 in
theorem tube_and_end_bilinear_forms_agree_above_half :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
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
    ∀ (a : Completion.Surface d) (e : Bool) (C : AdaptedNormalChart G),
      (∀ u ∈ C.chart.source,
        let p := surfaceChart d a (baseCoordinates u)
        baseCoordinates u ∈ W a ∧ C.chart u ∈ T.target ∧ q (T.symm (C.chart u)) < s ^ 2 ∧
        T.symm (C.chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩) →
      ∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        C.chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G C z hz hn)
          (normalChartVector G C z hz hn u) (normalChartVector G C z hz hn v) =
            coneTensor ν (b a) (A a) z u v := by
  intro K d ν
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro W b A htransition F T r₀ s hs hsr htube hinner hright hdisks hcore a e C hchart B hB z hz hn y hy hhigh
  obtain ⟨Y, hY, hyz, hgerm, havoid, _, hpoint, hvector⟩ :=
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
  have hnormal := originalCoordinates d ν W b A htransition a e z f p hf hp
    hbase hsurface hframe hn
  obtain ⟨hr, hi⟩ := patchBounds (endKnot (K := K) e)
    (ASDGeometry.normalProjection (f z)) s r₀ hnorm hsr (htube e) (hinner e)
  have hend := endCoordinates d e ν z Y p f B hB hdY hp hf hsplit havoid hr hi
  let DY := (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  intro u v
  have hcompare := samePair G B (normalChartPoint G C z hz hn) (endPoint G e (Y z) havoid)
    hpoint (normalChartVector G C z hz hn u) (normalChartVector G C z hz hn v)
    (endVector G e (Y z) havoid (DY u)) (endVector G e (Y z) havoid (DY v))
    (hvector u) (hvector v)
  calc
    _ = B (endPoint G e (Y z) havoid)
        (endVector G e (Y z) havoid (DY u))
        (endVector G e (Y z) havoid (DY v)) := hcompare
    _ = coneTensor ν (b a) (A a) z u v := (hend u v).trans (hnormal u v).symm

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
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
    ∀ (a : Completion.Surface d) (e : Bool) (C : AdaptedNormalChart G),
      (∀ u ∈ C.chart.source,
        let p := surfaceChart d a (baseCoordinates u)
        baseCoordinates u ∈ W a ∧ C.chart u ∈ T.target ∧ q (T.symm (C.chart u)) < s ^ 2 ∧
        T.symm (C.chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩) →
      ∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        C.chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G C z hz hn)
          (normalChartVector G C z hz hn u) (normalChartVector G C z hz hn v) =
            coneTensor ν (b a) (A a) z u v := tube_and_end_bilinear_forms_agree_above_half

end KnotHolonomy.ProofExecution20261113.OriginalTubeAndEndBilinearFormsAgreeAboveHalf
