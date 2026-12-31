import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions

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
open ASDGeometry ASDNormalConventions

namespace KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusNormalConvention

-- The frame is evaluated at the inverse image of the surface point.
-- Work in Model 4 so both the evaluation point and the ambient map
-- can change without introducing transports between tangent spaces.
set_option maxHeartbeats 900000 in
private theorem frameOfSameMaps
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C C' : AdaptedNormalChart G)
    (hf : ∀ z, C'.chart z = C.chart z)
    (hi : ∀ y, C'.chart.symm y = C.chart.symm y)
    (p : Completion.Surface d) (i : Fin 2) :
    letI := G.ambientCharts
    chartNormalFrame G C' p i = chartNormalFrame G C p i := by
  let := G.ambientCharts
  let := G.ambientManifold
  let v := EuclideanSpace.basisFun (Fin 4) ℝ (⟨i.val + 2, by omega⟩ : Fin 4)
  let read : (Model 4 → Completion.Ambient d) → Model 4 → Model 4 :=
    fun f x => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f x v
  have hmap : (C'.chart : Model 4 → Completion.Ambient d) = C.chart :=
    funext hf
  have hpoint := hi (Completion.surfaceMap d p)
  exact congrArg₂ read hmap hpoint

-- The first two arguments of the orientation form are supplied by the
-- same immersed surface. Its last two arguments are exactly the frames.
set_option maxHeartbeats 900000 in
private theorem orientationOfSameMaps
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C C' : AdaptedNormalChart G)
    (hf : ∀ z, C'.chart z = C.chart z)
    (hi : ∀ y, C'.chart.symm y = C.chart.symm y)
    (ht : C'.chart.target ⊆ C.chart.target)
    (hC : PositiveNormalChartCondition G C) :
    PositiveNormalChartCondition G C' := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  refine fun p hp v hv => ?_
  have h0 := frameOfSameMaps G C C' hf hi p 0
  have h1 := frameOfSameMaps G C C' hf hi p 1
  rw [h0, h1]
  exact hC p (ht hp) v hv

-- Equality on the entire coordinate space is important here. The
-- connection identity differentiates the normal block a second time.
set_option maxHeartbeats 900000 in
private theorem transitionsOfSameMaps
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C C' E E' : AdaptedNormalChart G)
    (hf : ∀ z, C'.chart z = C.chart z)
    (hi : ∀ y, E'.chart.symm y = E.chart.symm y) :
    normalTransition G C' E' = normalTransition G C E ∧
    baseTransition G C' E' = baseTransition G C E := by
  have hchange :
      (fun z : Model 4 => E'.chart.symm (C'.chart z)) =
      (fun z : Model 4 => E.chart.symm (C.chart z)) := by
    funext z
    exact (hi (C'.chart z)).trans (congrArg E.chart.symm (hf z))
  constructor
  · funext x
    unfold normalTransition
    rw [hchange]
  · funext x
    exact congrArg baseCoordinates (congrFun hchange (axisCoordinates x))

-- Use the source inclusion and the target inclusion at different indices.
-- Only the forward chart at the source and the inverse at the target
-- enter the two transition maps.
set_option maxHeartbeats 900000 in
private theorem connectionOfSameMaps
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D D' : Completion.Surface d → AdaptedNormalChart G)
    (g : ASDGeometry.Metric G)
    (hf : ∀ a z, (D' a).chart z = (D a).chart z)
    (hi : ∀ a y, (D' a).chart.symm y = (D a).chart.symm y)
    (hs : ∀ a, (D' a).chart.source ⊆ (D a).chart.source)
    (ht : ∀ a, (D' a).chart.target ⊆ (D a).chart.target)
    (hconn : NormalConnectionCompatibility G ⟨g, D, b, A⟩) :
    NormalConnectionCompatibility G ⟨g, D', b, A⟩ := by
  unfold NormalConnectionCompatibility
  intro a c x hx hy
  have hx₀ : axisCoordinates x ∈ (D a).chart.source :=
    hs a hx
  have hy₀ : (D a).chart (axisCoordinates x) ∈ (D c).chart.target := by
    rw [← hf a (axisCoordinates x)]
    exact ht c hy
  have hold := hconn a c x hx₀ hy₀
  obtain ⟨hnormal, hbase⟩ :=
    transitionsOfSameMaps G (D a) (D' a) (D c) (D' c) (hf a) (hi c)
  change
    let L := normalTransition G (D' a) (D' c)
    let f := baseTransition G (D' a) (D' c)
    PositiveOrthogonal (L x) ∧ ∀ v w : Model 2,
      (fderiv ℝ L x v) w +
        (A c (f x) (fderiv ℝ f x v)) • normalQuarterTurn (L x w) =
      (A a x v) • L x (normalQuarterTurn w)
  rw [hnormal, hbase]
  exact hold

set_option maxHeartbeats 900000 in
theorem halfRadiusNormalConvention :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  ∀ (s : ℝ)
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D D' : Completion.Surface d → AdaptedNormalChart G)
    (g : ASDGeometry.Metric G),
    (∀ a : Completion.Surface d,
      (∀ z, (D' a).chart z = (D a).chart z) ∧
      (∀ y, (D' a).chart.symm y = (D a).chart.symm y) ∧
      (D' a).chart.source = (D a).chart.source ∩ {z | normalRadius z < s / 2} ∧
      (D' a).chart.target = (D a).chart.target ∩
        (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2}) →
    (∀ a, PositiveNormalChartCondition G (D a)) →
    (∀ (metric : ASDGeometry.Metric G)
      (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
      NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩) →
    (∀ a, PositiveNormalChartCondition G (D' a)) ∧
    NormalConnectionCompatibility G ⟨g, D', b, A⟩ := by
  intro K d G s b A D D' g hcharts horient hconn
  have hs : ∀ a, (D' a).chart.source ⊆ (D a).chart.source := by
    intro a z hz
    rw [(hcharts a).2.2.1] at hz
    exact hz.1
  have ht : ∀ a, (D' a).chart.target ⊆ (D a).chart.target := by
    intro a y hy
    rw [(hcharts a).2.2.2] at hy
    exact hy.1
  constructor
  · intro a
    exact orientationOfSameMaps G (D a) (D' a)
      (hcharts a).1 (hcharts a).2.1 (ht a) (horient a)
  · exact connectionOfSameMaps G b A D D' g
      (fun a => (hcharts a).1) (fun a => (hcharts a).2.1)
      hs ht (hconn g b)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  ∀ (s : ℝ)
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D D' : Completion.Surface d → AdaptedNormalChart G)
    (g : ASDGeometry.Metric G),
    (∀ a : Completion.Surface d,
      (∀ z, (D' a).chart z = (D a).chart z) ∧
      (∀ y, (D' a).chart.symm y = (D a).chart.symm y) ∧
      (D' a).chart.source = (D a).chart.source ∩ {z | normalRadius z < s / 2} ∧
      (D' a).chart.target = (D a).chart.target ∩
        (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2}) →
    (∀ a, PositiveNormalChartCondition G (D a)) →
    (∀ (metric : ASDGeometry.Metric G)
      (surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)),
      NormalConnectionCompatibility G ⟨metric, D, surfaceMetrics, A⟩) →
    (∀ a, PositiveNormalChartCondition G (D' a)) ∧
    NormalConnectionCompatibility G ⟨g, D', b, A⟩ := halfRadiusNormalConvention

end KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusNormalConvention
