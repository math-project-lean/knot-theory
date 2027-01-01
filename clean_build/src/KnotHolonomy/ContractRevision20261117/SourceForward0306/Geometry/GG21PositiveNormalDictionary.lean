import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17Data

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalDictionary
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint ASDNormalConventions
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S)

include hS hPositive

/-- The ORIGINAL early positive-normal input applies to this very original
orbifold chart, through the actual atlas-reduction equality. This is not an
extra chart-positivity assumption and does not use late reductionEnds. -/
theorem actualAtlas_positiveNormalChart (p : Completion.Surface d) :
    PositiveNormalChartCondition S.completion (S.atlas.charts p).chart := by
  rw [hS.atlasReduction.1 p]
  exact hPositive.1 p

/-- Its genuine derivative normal frame is positive against the actual
ambient/surface orientations, not a separately chosen Euclidean frame. -/
theorem actualAtlas_normalFrame_positive (p : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ (q : Completion.Surface d),
      Completion.surfaceMap d q ∈ (S.atlas.charts p).chart.chart.target →
      ∀ v : Fin 2 → TangentSpace (𝓡 2) q,
        0 < S.completion.surfaceOrientation.topForm q v →
        0 < S.completion.ambientOrientation.topForm (Completion.surfaceMap d q)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) q (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) q (v 1),
            chartNormalFrame S.completion (S.atlas.charts p).chart q 0,
            chartNormalFrame S.completion (S.atlas.charts p).chart q 1] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  exact actualAtlas_positiveNormalChart S hS hPositive p

/-- The same original C0 input fixes the sign of transitions between actual
atlas normal planes. It does not yet identify an end tube or a linking class. -/
theorem actualAtlas_normalTransition_positiveOrthogonal
    (p q : Completion.Surface d) (a : Model 2)
    (ha : axisCoordinates a ∈ (S.atlas.charts p).chart.chart.source)
    (hq : (S.atlas.charts p).chart.chart (axisCoordinates a) ∈
      (S.atlas.charts q).chart.chart.target) :
    PositiveOrthogonal (normalTransition S.completion
      (S.atlas.charts p).chart (S.atlas.charts q).chart a) := by
  have hp := hS.atlasReduction.1 p
  have hq' := hS.atlasReduction.1 q
  have ha' : axisCoordinates a ∈ (S.metricData.normalCharts p).chart.source := by
    simpa only [hp] using ha
  have hb' : (S.metricData.normalCharts p).chart (axisCoordinates a) ∈
      (S.metricData.normalCharts q).chart.target := by
    simpa only [hp,hq'] using hq
  have h := (hPositive.2 p q a ha' hb').1
  simpa only [hp,hq'] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalDictionary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalDictionary.actualAtlas_positiveNormalChart
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalDictionary.actualAtlas_normalFrame_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalDictionary.actualAtlas_normalTransition_positiveOrthogonal
