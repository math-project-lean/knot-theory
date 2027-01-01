import KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

/-!
One raw tensor on the original ambient tangent carrier, chosen from the original
chartThom tensors on their actual union and zero outside that union. The actual
overlap theorem makes the choice independent of the chart. The literal original
normalDisk integral and surface restriction then concern this SAME tensor.

This file does not assert smooth extension across the boundary of the chart
union, the global Cartan relation, surface integrability, or the relative Euler
comparison. In particular its partial outputs are not NormalEulerThomOutput.
The disk and overlap imports require separate exact-source qualification before
this candidate can receive native qualification or be adopted.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions

namespace KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw
open KnotHolonomy.ContractRevision20261025
open NativeNormalThomLocal NativeNormalDiskThom NativeNormalCurvatureGluing
open NativeNormalThomOverlap

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The actual union of the original normal-chart targets. -/
def normalChartRegion (S : ASDSetup.Raw.{u} d nu omega) :
    Set (Completion.Ambient d) :=
  ⋃ s : Completion.Surface d, (S.metricData.normalCharts s).chart.target

theorem normalChartRegion_isOpen (S : ASDSetup.Raw.{u} d nu omega) :
    IsOpen (normalChartRegion S) :=
  isOpen_iUnion (fun s => (S.metricData.normalCharts s).chart.open_target)

theorem normalChartRegion_contains_surface (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    range (Completion.surfaceMap d) ⊆ normalChartRegion S := by
  rintro _ ⟨p, rfl⟩
  exact mem_iUnion.mpr ⟨p, hS.metric.2.1.1 p⟩

theorem normalReduction_subset_normalChartRegion (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    (S.normalReduction.neighborhood : Set (Completion.Ambient d)) ⊆
      normalChartRegion S := hS.angular.1

/-- A chart index is chosen only at an actual point of the chart union. -/
def normalChartIndex (S : ASDSetup.Raw.{u} d nu omega)
    (q : Completion.Ambient d) (hq : q ∈ normalChartRegion S) : Completion.Surface d :=
  (mem_iUnion.mp hq).choose

theorem normalChartIndex_mem (S : ASDSetup.Raw.{u} d nu omega)
    (q : Completion.Ambient d) (hq : q ∈ normalChartRegion S) :
    q ∈ (S.metricData.normalCharts (normalChartIndex S q hq)).chart.target :=
  (mem_iUnion.mp hq).choose_spec

/-- A raw ambient tensor. Its zero branch is a definition, not an assertion of
smoothness at the boundary of the actual chart union. -/
def rawGlobalThom (S : ASDSetup.Raw.{u} d nu omega) : AmbientTwoForm S.completion := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  classical
  exact fun q => if hq : q ∈ normalChartRegion S then
    chartThom S (normalChartIndex S q hq) q else 0

/-- The pointwise choice agrees with every original chart that contains q. -/
theorem rawGlobalThom_eq_chart (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (q : Completion.Ambient d)
    (hq : q ∈ (S.metricData.normalCharts s).chart.target) :
    rawGlobalThom S q = chartThom S s q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  classical
  have hU : q ∈ normalChartRegion S := mem_iUnion.mpr ⟨s, hq⟩
  change (if h : q ∈ normalChartRegion S then
    chartThom S (normalChartIndex S q h) q else 0) = _
  rw [dif_pos hU]
  exact chartThom_agrees S hS (normalChartIndex S q hU) s q
    (normalChartIndex_mem S q hU) hq

theorem rawGlobalThom_eq_zero (S : ASDSetup.Raw.{u} d nu omega)
    (q : Completion.Ambient d) (hq : q ∉ normalChartRegion S) :
    rawGlobalThom S q = 0 := by
  classical
  simp only [rawGlobalThom, dif_neg hq]

/-- Equality with the chosen chart holds on an actual open neighborhood, not
only at the point used for the chart selection. -/
theorem rawGlobalThom_eventually_eq_chart (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (q : Completion.Ambient d)
    (hq : q ∈ (S.metricData.normalCharts s).chart.target) :
    ∀ᶠ p in 𝓝 q, rawGlobalThom S p = chartThom S s p := by
  filter_upwards [(S.metricData.normalCharts s).chart.open_target.mem_nhds hq]
    with p hp
  exact rawGlobalThom_eq_chart S hS s p hp

theorem localThomBilinear_swap (chi : ℝ → ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v w : Model 4) :
    localThomBilinear chi a z v w = -localThomBilinear chi a z w v := by
  rw [localThomBilinear_apply, localThomBilinear_apply]
  unfold localNormalCurvature
  ring

theorem chartThom_swap (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (q : Completion.Ambient d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v w : TangentSpace (𝓡 4) q,
      chartThom S s q ![v,w] = -chartThom S s q ![w,v] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro v w
  rw [chartThom_apply, chartThom_apply]
  exact localThomBilinear_swap S.cutoff (S.metricData.normalConnections s)
    ((S.metricData.normalCharts s).chart.symm q)
    (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm q v)
    (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm q w)

/-- Global alternation is separate from the still-open global smoothness. -/
theorem rawGlobalThom_alternating (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (q : Completion.Ambient d) (v w : TangentSpace (𝓡 4) q),
      rawGlobalThom S q ![v,w] = -rawGlobalThom S q ![w,v] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q v w
  by_cases hq : q ∈ normalChartRegion S
  · obtain ⟨s, hs⟩ := mem_iUnion.mp hq
    rw [rawGlobalThom_eq_chart S hS s q hs]
    exact chartThom_swap S s q v w
  · rw [rawGlobalThom_eq_zero S q hq]
    simp

/-- The literal original disk integral is unchanged when chartThom is
replaced by the SAME raw tensor on the actual whole disk image. -/
theorem rawGlobalThom_normalDiskIntegral_eq (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (x : Model 2) (r : ℝ)
    (hsource : ∀ z ∈ Metric.closedBall (0 : Model 2) 1,
      axisCoordinates x + r • normalInclusion z ∈
        (S.metricData.normalCharts s).chart.source) :
    normalDiskIntegral S.completion (rawGlobalThom S) (S.metricData.normalCharts s) x r =
      normalDiskIntegral S.completion (chartThom S s) (S.metricData.normalCharts s) x r := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  unfold normalDiskIntegral
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have ht : normalDisk S.completion (S.metricData.normalCharts s) x r z ∈
      (S.metricData.normalCharts s).chart.target :=
    (S.metricData.normalCharts s).chart.map_source (hsource z hz)
  exact congrArg
    (fun (T : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4)
        (normalDisk S.completion (S.metricData.normalCharts s) x r z)) ℝ) =>
      T (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 4)
        (normalDisk S.completion (S.metricData.normalCharts s) x r) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    (rawGlobalThom_eq_chart S hS s _ ht)

/-- The original conditional fiber-period output for this single actual raw
ambient tensor. This does not assert the existence of qualifying radii. -/
theorem rawGlobalThom_fiber_output (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) : NormalThomFiberOutput S (rawGlobalThom S) := by
  intro s x r hr htail hsource
  rw [rawGlobalThom_normalDiskIntegral_eq S hS s x r hsource]
  exact chartThom_normalDiskIntegral S hS s x r hr htail hsource

/-- Actual integrability on any disk satisfying the original fiber-output
conditions. No surface/core/end integrability is inferred from this result. -/
theorem rawGlobalThom_normalDisk_integrable (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (x : Model 2)
    (r : ℝ) (hr : 0 < r) (htail : S.cutoff r = 0)
    (hsource : ∀ z ∈ Metric.closedBall (0 : Model 2) 1,
      axisCoordinates x + r • normalInclusion z ∈
        (S.metricData.normalCharts s).chart.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    IntegrableOn (fun z : Model 2 =>
      rawGlobalThom S (normalDisk S.completion (S.metricData.normalCharts s) x r z)
        (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 4)
          (normalDisk S.completion (S.metricData.normalCharts s) x r) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      (Metric.closedBall (0 : Model 2) 1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  by_contra hn
  have hz := integral_undef hn
  have hp := rawGlobalThom_fiber_output S hS s x r hr htail hsource
  exact one_ne_zero (hp.symm.trans hz)

/-- The surface comparison concerns the actualNormalCurvature already
constructed on the original surface, with the unchanged negative sign. -/
theorem rawGlobalThom_restriction (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    ThomRestrictionComparison S (rawGlobalThom S) (actualNormalCurvature S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro p v
  rw [rawGlobalThom_eq_chart S hS p (Completion.surfaceMap d p)
    (hS.metric.2.1.1 p)]
  exact chartThom_surface_restriction S hS p p (hS.metric.2.1.1 p) v

/-- Only the literal curvature representation, conditional fiber period and
surface restriction are packaged. SmoothAmbientTwoForm, Cartan gluing,
SurfaceIntegrable, framing correction and Euler comparison remain open. -/
theorem original_raw_normal_thom_exists (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    ∃ (B : SurfaceTwoForm S.completion) (T : AmbientTwoForm S.completion),
      NormalCurvatureRepresents S B ∧ NormalThomFiberOutput S T ∧
      ThomRestrictionComparison S T B ∧
      (∀ (s : Completion.Surface d) (q : Completion.Ambient d),
        q ∈ (S.metricData.normalCharts s).chart.target → T q = chartThom S s q) := by
  refine ⟨actualNormalCurvature S, rawGlobalThom S,
    actualNormalCurvature_represents S hS hP, rawGlobalThom_fiber_output S hS,
    rawGlobalThom_restriction S hS, ?_⟩
  exact fun s q hq => rawGlobalThom_eq_chart S hS s q hq

end KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw
