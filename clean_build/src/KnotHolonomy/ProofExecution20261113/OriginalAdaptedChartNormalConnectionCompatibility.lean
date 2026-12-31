import KnotHolonomy.ProofExecution20261113.OriginalChartOverlapDeterminesNormalBlocks
import KnotHolonomy.ProofExecution20261113.OriginalAngularCoordinatesRotateOnOverlapsAndEnds
import KnotHolonomy.ProofExecution20261113.OriginalFrameTransitionSatisfiesTheNormalConnectionLaw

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry ASDNormalConventions
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame
open OriginalChartOverlapDeterminesNormalBlocks
open OriginalAngularCoordinatesRotateOnOverlapsAndEnds

open CompletionRelativeNormalMetric CompletionMetricCompatibleNormalConnection
open OriginalFrameTransitionSatisfiesTheNormalConnectionLaw

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedChartNormalConnectionCompatibility

-- Read the first two component equations of angularCoordinates.
-- The inverse change gives the transpose and would reverse the sign
-- of the coefficient v. Here the target index is the first one.
set_option maxHeartbeats 900000 in
private theorem actualRotation :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t p : Completion.Surface d) (L : Model 2 →L[ℝ] Model 2),
    p ∈ localBaseSet d t ∩ localBaseSet d s →
    L = (normalCoordinates d t p).comp (normalVector d s p) →
    let u := frameTransition d t s p 0 0
    let v := frameTransition d t s p 1 0
    ∀ w : Model 2, (L w) 0 = u * w 0 - v * w 1 ∧
      (L w) 1 = v * w 0 + u * w 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro s t p L hp hL w
  have h := (angularCoordinates d).2.1 t s p hp w
  rw [hL]
  exact ⟨h.1, h.2.1⟩

-- Keep the same base point while reading the frame coordinates for all
-- vectors. The quantifier over w lies inside the eventual statement.
set_option maxHeartbeats 900000 in
private theorem rotationNear :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t : Completion.Surface d) (x : Model 2)
    (g : Model 2 → Model 2 →L[ℝ] Model 2),
    (∀ᶠ y in 𝓝 x,
      let p := surfaceChart d s y
      p ∈ localBaseSet d t ∩ localBaseSet d s ∧
      g y = (normalCoordinates d t p).comp (normalVector d s p)) →
      ∀ᶠ y in 𝓝 x,
        let u := frameTransition d t s (surfaceChart d s y) 0 0
        let v := frameTransition d t s (surfaceChart d s y) 1 0
        ∀ w : Model 2, (g y w) 0 = u * w 0 - v * w 1 ∧
          (g y w) 1 = v * w 0 + u * w 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro s t x g h
  filter_upwards [h] with y hy
  exact actualRotation d s t (surfaceChart d s y) (g y) hy.1 hy.2

-- All chart and connection hypotheses are independent of the metric
-- fields, so the same overlaps certify every choice of those fields.
set_option maxHeartbeats 900000 in
theorem chartNormalConnection :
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
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) →
    (∀ a, ∀ z ∈ (D a).chart.source, ASDGeometry.baseCoordinates z ∈ W a) →
    (∀ (a c : Completion.Surface d) (z : Model 4),
      z ∈ (D c).chart.source →
      (D c).chart z ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ ASDGeometry.baseCoordinates
      ContDiffAt ℝ ∞ f z ∧
      p =ᶠ[𝓝 z] surfaceChart d a ∘ ASDGeometry.baseCoordinates ∘ f ∧
      ∀ᶠ y in 𝓝 z, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) →
    (∀ (s t : Completion.Surface d) (x : Model 2),
      ASDNormalConventions.axisCoordinates x ∈ (D s).chart.source →
      (D s).chart (ASDNormalConventions.axisCoordinates x) ∈ (D t).chart.target →
      let g := ASDNormalConventions.normalTransition G (D s) (D t)
      let b := ASDNormalConventions.baseTransition G (D s) (D t)
      x ∈ W s ∧ b x ∈ W t ∧ DifferentiableAt ℝ b x ∧
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s ∧
      ∀ᶠ y in 𝓝 x,
        let u := frameTransition d t s (surfaceChart d s y) 0 0
        let v := frameTransition d t s (surfaceChart d s y) 1 0
        ∀ w : Model 2, (g y w) 0 = u * w 0 - v * w 1 ∧
          (g y w) 1 = v * w 0 + u * w 1) ∧
    ∀ (metric : ASDGeometry.Metric G)
      (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
      ASDNormalConventions.NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro W D A hW hsource hover
  have hbase : ∀ a, IsOpen (W a) ∧ W a ⊆ (surfaceChart d a).source :=
    fun a => ⟨(hW a).1, (hW a).2.1⟩
  have haxis : ∀ (s t : Completion.Surface d) (x : Model 2),
      ASDNormalConventions.axisCoordinates x ∈ (D s).chart.source →
      (D s).chart (ASDNormalConventions.axisCoordinates x) ∈ (D t).chart.target →
      let g := ASDNormalConventions.normalTransition G (D s) (D t)
      let b := ASDNormalConventions.baseTransition G (D s) (D t)
      x ∈ W s ∧ b x ∈ W t ∧ DifferentiableAt ℝ b x ∧
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s ∧
      ∀ᶠ y in 𝓝 x,
        let u := frameTransition d t s (surfaceChart d s y) 0 0
        let v := frameTransition d t s (surfaceChart d s y) 1 0
        ∀ w : Model 2, (g y w) 0 = u * w 0 - v * w 1 ∧
          (g y w) 1 = v * w 0 + u * w 1 := by
    intro s t x hx ht
    obtain ⟨hxs, hxt, hdb, he, hnear⟩ :=
      chartOverlapBlocks d W D hbase hsource hover s t x hx ht
    exact ⟨hxs, hxt, hdb, he,
      rotationNear d s t x (normalTransition G (D s) (D t)) hnear⟩
  refine ⟨haxis, ?_⟩
  intro metric surfaceMetrics
  unfold ASDNormalConventions.NormalConnectionCompatibility
  intro s t x hx ht
  let g := normalTransition G (D s) (D t)
  let b := baseTransition G (D s) (D t)
  obtain ⟨hxs, hxt, hdb, he, hg⟩ := haxis s t x hx ht
  exact frameTransitionConnectionLaw d s t W A hW x b g hxs hdb hxt he hg

private theorem checkedExpected :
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
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) →
    (∀ a, ∀ z ∈ (D a).chart.source, ASDGeometry.baseCoordinates z ∈ W a) →
    (∀ (a c : Completion.Surface d) (z : Model 4),
      z ∈ (D c).chart.source →
      (D c).chart z ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ ASDGeometry.baseCoordinates
      ContDiffAt ℝ ∞ f z ∧
      p =ᶠ[𝓝 z] surfaceChart d a ∘ ASDGeometry.baseCoordinates ∘ f ∧
      ∀ᶠ y in 𝓝 z, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) →
    (∀ (s t : Completion.Surface d) (x : Model 2),
      ASDNormalConventions.axisCoordinates x ∈ (D s).chart.source →
      (D s).chart (ASDNormalConventions.axisCoordinates x) ∈ (D t).chart.target →
      let g := ASDNormalConventions.normalTransition G (D s) (D t)
      let b := ASDNormalConventions.baseTransition G (D s) (D t)
      x ∈ W s ∧ b x ∈ W t ∧ DifferentiableAt ℝ b x ∧
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s ∧
      ∀ᶠ y in 𝓝 x,
        let u := frameTransition d t s (surfaceChart d s y) 0 0
        let v := frameTransition d t s (surfaceChart d s y) 1 0
        ∀ w : Model 2, (g y w) 0 = u * w 0 - v * w 1 ∧
          (g y w) 1 = v * w 0 + u * w 1) ∧
    ∀ (metric : ASDGeometry.Metric G)
      (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
      ASDNormalConventions.NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩ := chartNormalConnection

end KnotHolonomy.ProofExecution20261113.OriginalAdaptedChartNormalConnectionCompatibility
