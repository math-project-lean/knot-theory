import KnotHolonomy.ProofExecution20261113.OriginalOneTubeHasExactConeAndAngularTransitionLaws
import KnotHolonomy.ProofExecution20261113.OriginalTubeAndEndBilinearFormsAgreeAboveHalf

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
open OriginalUniformRelativeTubeHasClosedSmallerImages
open OriginalAdaptedChartsRestrictToPrescribedBaseWindows
open OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
open OriginalOneTubeHasExactConeAndAngularTransitionLaws
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf

namespace KnotHolonomy.ProofExecution20261113.OriginalOneClosedSubtubeFitsBothActualEndMetrics

-- Fix a single radius before taking any chart. The two bounds on
-- the end knots are independent, including on the incoming unknot.
set_option maxHeartbeats 900000 in
private theorem commonRadius (K : Representative) (r₀ : ℝ) (hr : 0 < r₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r₀ ∧ ∀ e : Bool, s ≤ innerRadius (endKnot (K := K) e) := by
  let r := fun e : Bool => innerRadius (endKnot (K := K) e)
  have hp (e : Bool) : 0 < r e := innerRadius_pos _
  let s := min r₀ (min (r false) (r true))
  have hs : 0 < s := lt_min hr (lt_min (hp false) (hp true))
  have hb : s ≤ min (r false) (r true) := min_le_right _ _
  refine ⟨s, hs, min_le_left _ _, ?_⟩
  intro e
  cases e with
  | false => exact hb.trans (min_le_left _ _)
  | true => exact hb.trans (min_le_right _ _)

-- The half-radius set is closed in the entire ambient manifold.
-- To see that it fits inside the open cover we use the strict
-- inequality between the two squared radii before applying F.
set_option maxHeartbeats 900000 in
private theorem coveredHalfTube :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (D : Completion.Surface d → AdaptedNormalChart G),
    0 < s →
    IsClosed (F '' {x | q x ≤ (s / 2) ^ 2}) →
    (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} →
    {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} →
    let H := F '' {x | q x ≤ (s / 2) ^ 2}
    IsClosed H ∧ H ⊆ (⋃ a, (D a).chart.target) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T s D hs hclosed hcover hopen
  have hsq : (s / 2) ^ 2 < s ^ 2 :=
    (sq_lt_sq₀ (half_pos hs).le hs.le).mpr (half_lt_self hs)
  have hsub : {x | q x ≤ (s / 2) ^ 2} ⊆ {x | q x < s ^ 2} := by
    intro x hx
    exact lt_of_le_of_lt (show q x ≤ (s / 2) ^ 2 from hx) hsq
  refine ⟨hclosed, ?_⟩
  rw [hcover, hopen]
  exact Set.image_mono hsub

-- Retain the inverse normal vector itself at every source point,
-- including the axis. Both the small-radius inclusion and the
-- end-coordinate comparison will use this same preimage.
set_option maxHeartbeats 900000 in
private theorem readCharts :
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
    (s : ℝ) (W : Completion.Surface d → Set (Model 2))
    (D : Completion.Surface d → AdaptedNormalChart G),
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
        (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) →
    ∀ (a : Completion.Surface d) (u : Model 4), u ∈ (D a).chart.source →
      let p := surfaceChart d a (baseCoordinates u)
      baseCoordinates u ∈ W a ∧
      (D a).chart u ∈ T.target ∧
      q (T.symm ((D a).chart u)) < s ^ 2 ∧
      T.symm ((D a).chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩ ∧
      q (T.symm ((D a).chart u)) = normalRadius u ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro T s W D hD a u hu
  obtain ⟨hsource, htarget, _, hread, _⟩ := hD a
  have hbase : baseCoordinates u ∈ W a := by
    have hu' := hu
    rw [hsource] at hu'
    exact hu'.1
  have htarget' : (D a).chart u ∈ (D a).chart.target := (D a).chart.map_source hu
  rw [htarget] at htarget'
  have ht : (D a).chart u ∈ T.target := htarget'.1
  have hq : q (T.symm ((D a).chart u)) < s ^ 2 := htarget'.2.2.2
  obtain ⟨hv, hr, _, _⟩ := hread u hu
  exact ⟨hbase, ht, hq, hv, hr⟩

-- Recover membership in the closed image using the actual right
-- inverse of F, rather than a choice of representatives in the cover.
set_option maxHeartbeats 900000 in
private theorem imageOfSmallCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (C : AdaptedNormalChart G),
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ z ∈ C.chart.source, C.chart z ∈ T.target ∧
      q (T.symm (C.chart z)) = normalRadius z ^ 2) →
    ∀ z ∈ C.chart.source, normalRadius z < s / 2 →
      C.chart z ∈ F '' {x | q x ≤ (s / 2) ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T s C hright hchart z hz hsmall
  obtain ⟨ht, hq⟩ := hchart z hz
  have hnonneg : 0 ≤ normalRadius z := Real.sqrt_nonneg _
  have hsq : normalRadius z ^ 2 ≤ (s / 2) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsmall.le 2
  have hbound : q (T.symm (C.chart z)) ≤ (s / 2) ^ 2 := hq.le.trans hsq
  exact ⟨T.symm (C.chart z), hbound, hright (C.chart z) ht⟩

-- First take the full open chart family at s and only then the
-- closed image at s/2. The latter use of the tube theorem does not
-- replace the charts or the metric and connection on the base.
set_option maxHeartbeats 900000 in
theorem one_closed_subtube_fits_both_actual_end_metrics :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∃ s : ℝ, 0 < s ∧
  ∃ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d)),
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
    ∀ (a : Completion.Surface d) (e : Bool)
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
            coneTensor ν (b a) (A a) z u v := by
  intro K d ν
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  obtain ⟨W, b, A, hW, htransition, F, T, r₀, hr, htube, _, _, _, _, _, _, _,
    hright, _, _, hnative, hsmall⟩ :=
    one_tube_has_exact_cone_and_angular_transition_laws d
  obtain ⟨s, hs, hsr, hinner⟩ := commonRadius K r₀ hr
  obtain ⟨_, hcore, D, hD, hcover, hopen, hoverlap⟩ := hsmall s hs hsr
  have hhalf : 0 < s / 2 := half_pos hs
  have hhalfr : s / 2 ≤ r₀ := (half_lt_self hs).le.trans hsr
  have hclosed := (hsmall (s / 2) hhalf hhalfr).1
  let H := F '' {x | q x ≤ (s / 2) ^ 2}
  obtain ⟨hH, hsub⟩ := coveredHalfTube d F T s D hs hclosed hcover hopen
  have hread := readCharts d T s W D hD
  refine ⟨s, hs, b, A, D, H, hH, hsub, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(hD a).2.2.1, (hW a).2.2.2⟩
  · intro a
    apply imageOfSmallCoordinates d F T s (D a) hright
    intro z hz
    obtain ⟨_, ht, _, _, hq⟩ := hread a z hz
    exact ⟨ht, hq⟩
  · intro a c x hx ht
    obtain ⟨hy, heq, hf, _, _, _, _, hderiv, hoff⟩ := hoverlap a c x hx ht
    exact ⟨hy, heq, hf, hderiv, hoff⟩
  · intro a e
    have hdisks :
        ∀ (j : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
          ‖v‖ < tubeRadius (endKnot (K := K) j) →
          F ⟨endSurface d j p, endNormalFrame d j p v⟩ = endDiskMap d j p v := by
      intro j p v hv
      exact (hnative j p v hv).2.1
    have hchart :
        ∀ u ∈ (D a).chart.source,
          let p := surfaceChart d a (baseCoordinates u)
          baseCoordinates u ∈ W a ∧ (D a).chart u ∈ T.target ∧
          q (T.symm ((D a).chart u)) < s ^ 2 ∧
          T.symm ((D a).chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩ := by
      intro u hu
      obtain ⟨hw, ht, hradius, hv, _⟩ := hread a u hu
      exact ⟨hw, ht, hradius, hv⟩
    exact tube_and_end_bilinear_forms_agree_above_half d ν W b A htransition
      F T r₀ s hs hsr htube hinner hright hdisks hcore a e (D a) hchart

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
    ∀ (a : Completion.Surface d) (e : Bool)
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
            coneTensor ν (b a) (A a) z u v := one_closed_subtube_fits_both_actual_end_metrics

end KnotHolonomy.ProofExecution20261113.OriginalOneClosedSubtubeFitsBothActualEndMetrics
