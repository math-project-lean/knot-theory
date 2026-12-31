import KnotHolonomy.ProofExecution20261113.OriginalSmallNativeTubeLiesInTheAdaptedChartUnion
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularPullbackDeterminesTheActualComplementForm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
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
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalSmallNativeTubeLiesInTheAdaptedChartUnion
open OriginalNativeAngularPullbackDeterminesTheActualComplementForm

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeAngularFormVanishesOutsideTheAdaptedChartUnion

-- First recover the value on every tangent, including tangents that
-- were not specified as parameter derivatives. The inverse differential
-- in the parent theorem supplies exactly those lifts.
private theorem vanishBeyondRadius
    (k : Representative) (s : ℝ) (χ : ℝ → ℝ)
    (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (hχ : ∀ t, s ≤ t → χ t = 0)
    (hpull : ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
      nativeTubeOneFormPullback k ηe p v =
        χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) :
    ∀ q : KnotHolonomy.Family.KnotComplement.Complement k,
      q ∈ puncturedTube k → s ≤ ‖(tubeInverse k q).2‖ → ηe q = 0 := by
  have hinv := (nativeAngularEvaluation k χ ηe hpull).1
  intro q hq hlarge
  have hz : χ ‖(tubeInverse k q).2‖ = 0 :=
    hχ _ hlarge
  apply ContinuousLinearMap.ext
  intro w
  change ηe q w = 0
  calc
    ηe q w = χ ‖(tubeInverse k q).2‖ * sourceAngularForm (tubeInverse k q)
        (mfderiv (𝓡 3) sourceModel (tubeInverse k) q w) := hinv q hq w
    _ = 0 := by rw [hz, zero_mul]

-- No height restriction occurs in this part. Failure of membership of
-- the end point rules out the strict radius inequality, provided only
-- that the spatial point is actually in the punctured tube.
private theorem vanishOutsideUnion :
∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
  let G := CompletionGeometryAssembly.geometryData d
  let k := ASDGeometry.endKnot (K := K) e
  ∀ (D : Completion.Surface d → AdaptedNormalChart G) (s : ℝ)
    (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ),
    (∀ q, q ∉ puncturedTube k → ηe q = 0) →
    (∀ q, q ∈ puncturedTube k → s ≤ ‖(tubeInverse k q).2‖ → ηe q = 0) →
    (∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      let c := endBoundaryPoint G e p hp
      c ∈ puncturedTube k → ‖(tubeInverse k c).2‖ < s →
      openEndMap (d := d) e p ∈ (⋃ a, (D a).chart.target)) →
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      openEndMap (d := d) e p ∉ (⋃ a, (D a).chart.target) →
      ηe (endBoundaryPoint G e p hp) = 0 := by
  intro K d e G k D s ηe hoff hlarge hsmall p hp hout
  let c := endBoundaryPoint G e p hp
  by_cases hc : c ∈ puncturedTube k
  · have hge : s ≤ ‖(tubeInverse k c).2‖ := by
      apply le_of_not_gt
      intro hlt
      exact hout (hsmall p hp hc hlt)
    exact hlarge c hc hge
  · exact hoff c hc

-- The interior assumption is made on the literal chart source and
-- requires the pair of normal coordinates to be nonzero. The inverse
-- chart supplied by the geometry discharges the two domain conditions.
private theorem evaluateInsideUnion :
∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
  let G := CompletionGeometryAssembly.geometryData d
  let k := ASDGeometry.endKnot (K := K) e
  ∀ (D : Completion.Surface d → AdaptedNormalChart G)
    (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      openEndMap (d := d) e p ∈ (⋃ a, (D a).chart.target) →
      ∃ (a : Completion.Surface d) (z : Model 4)
        (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        (D a).chart z = openEndMap (d := d) e p ∧
        normalChartPoint G (D a) z hz hn = endPoint G e p hp) →
    (∀ (a : Completion.Surface d) (z : Model 4)
          (_hz : z ∈ (D a).chart.source) (_hn : ¬ (z 2 = 0 ∧ z 3 = 0))
          (p : UnitS3 × Completion.PositiveTime)
          (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
          (D a).chart z = openEndMap (d := d) e p →
          1 / 2 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
            η (endPoint G e p hp) (endVector G e p hp v) =
              ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      openEndMap (d := d) e p ∈ (⋃ a, (D a).chart.target) →
      1 / 2 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro K d e G k D ηe η hlift hchart p hp hin ht v
  obtain ⟨a, z, hz, hn, he, _⟩ := hlift p hp hin
  exact hchart a z hz hn p hp he ht v

-- The two vanishing hypotheses live on different complements. The
-- global one is used on a subtype whose value is the ambient point.
-- The other one is evaluated on the actual boundary complement.
private theorem extendToEnd :
∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
  let G := CompletionGeometryAssembly.geometryData d
  let k := ASDGeometry.endKnot (K := K) e
  ∀ (U : Set (Completion.Ambient d))
    (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    let O : Set (ASDGeometry.Complement G) := {q | q.val ∈ U}
    (∀ q, q ∉ O → η q = 0) →
    (∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      openEndMap (d := d) e p ∉ U →
      ηe (endBoundaryPoint G e p hp) = 0) →
    (∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      openEndMap (d := d) e p ∈ U →
      1 / 2 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        η (endPoint G e p hp) (endVector G e p hp v) =
          ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro K d e G k U ηe η O hoff hout hin p hp ht v
  by_cases hmem : openEndMap (d := d) e p ∈ U
  · have hhalf : (1 : ℝ) / 2 < 1 := by norm_num
    exact hin p hp hmem (hhalf.trans ht) v
  · have hnot : endPoint G e p hp ∉ O := hmem
    have hglobal := hoff (endPoint G e p hp) hnot
    have hboundary := hout p hp hmem
    calc
      η (endPoint G e p hp) (endVector G e p hp v) = 0 := by
        exact DFunLike.congr_fun hglobal (endVector G e p hp v)
      _ = ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
        exact (DFunLike.congr_fun hboundary (endSpatialVector G e p hp v)).symm

-- The only differential input on the interior is the stated equation.
-- The exterior conclusion precedes the quantifier over the global form,
-- so it also applies before a particular extension has been chosen.
theorem nativeAngularFormVanishesOutsideTheAdaptedChartUnion :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ) (D : Completion.Surface d → AdaptedNormalChart G),
    0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) →
    (⋃ a, (D a).chart.target) = F '' {x | q x < s ^ 2} →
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
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
        openEndMap (d := d) e p ∉ (⋃ a, (D a).chart.target) →
        ηe (endBoundaryPoint G e p hp) = 0) ∧
      ∀ η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
        (∀ q, q ∉ O → η q = 0) →
        (∀ (a : Completion.Surface d) (z : Model 4)
          (_hz : z ∈ (D a).chart.source) (_hn : ¬ (z 2 = 0 ∧ z 3 = 0))
          (p : UnitS3 × Completion.PositiveTime)
          (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
          (D a).chart z = openEndMap (d := d) e p →
          1 / 2 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
            η (endPoint G e p hp) (endVector G e p hp v) =
              ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v)) →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
            η (endPoint G e p hp) (endVector G e p hp v) =
              ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro F T r₀ s D hs hsr hends hnative hcover e χ ηe hχ hoff hpull
  let k := ASDGeometry.endKnot (K := K) e
  let U := ⋃ a, (D a).chart.target
  have hgeometry :=
    smallNativeTubeLiesInTheAdaptedChartUnion d F T r₀ s D hs hsr hends hnative hcover e
  have hsmall :
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
        let c := endBoundaryPoint G e p hp
        c ∈ puncturedTube k → ‖(tubeInverse k c).2‖ < s →
        openEndMap (d := d) e p ∈ U := by
    intro p hp c hc hlt
    exact ((hgeometry p hp).2 hc hlt).1
  have hlarge := vanishBeyondRadius k s χ ηe hχ hpull
  have hout := vanishOutsideUnion d e D s ηe hoff hlarge hsmall
  refine ⟨hout, ?_⟩
  intro η hglobal hchart
  have hin := evaluateInsideUnion d e D ηe η
    (fun p hp => (hgeometry p hp).1) hchart
  exact extendToEnd d e U ηe η hglobal hout hin

end KnotHolonomy.ProofExecution20261113.OriginalNativeAngularFormVanishesOutsideTheAdaptedChartUnion
