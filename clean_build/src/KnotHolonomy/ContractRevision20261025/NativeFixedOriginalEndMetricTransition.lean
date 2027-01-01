import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

/-!
The actual product-end metric in ONE FIXED original normal chart.

An external canonical chart is not a member of an arbitrary existing Raw's
normal-chart family. We therefore use the actual chart transition and its
actual derivative to compare both metric expressions on the same complement
point and the same tangent vectors. No normal-frame orthogonality, connection
transformation law, curvature vanishing, or integrability is an input.

The final identity recovers the fixed original chart's actual normal
connection coefficient from the actual canonical tube metric. The complete
true-speed tube tensor and the literal time > 1 restriction remain visible.
Extracting a normal-connection transformation law from this off-axis metric
identity requires a further axis-jet argument; that argument is not claimed
here. No canonical zero connection is substituted for an arbitrary Raw.

This is an uncompiled source draft. Its canonical chart/metric-transport
dependencies still require their separate exact native qualifications.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeFixedOriginalEndMetricTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Evaluation of the SAME original metric through a genuine adapted chart.
Only original normalChartPoint/normalChartVector are used. -/
def chartMetricValue (G : Completion.Geometry d) (M : ASDGeometry.Metric G)
    (C : AdaptedNormalChart G) (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v w : Model 4) : ℝ :=
  M.tensor (normalChartPoint G C z hz hn)
    (normalChartVector G C z hz hn v) (normalChartVector G C z hz hn w)

/-- Full metric naturality under the actual transition. The target chart is
arbitrary; no membership in a chosen MetricData family is required. -/
theorem chartMetricValue_transition (G : Completion.Geometry d)
    (M : ASDGeometry.Metric G) (C D : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hy : C.chart z ∈ D.chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v w : Model 4) :
    chartMetricValue G M D (chartTransition G C D z) (D.chart.map_target hy)
      (chartTransition_off_axis G C D z hz hy hn)
      (fderiv ℝ (chartTransition G C D) z v)
      (fderiv ℝ (chartTransition G C D) z w) =
        chartMetricValue G M C z hz hn v w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let F := chartTransition G C D
  have hzt : F z ∈ D.chart.source := D.chart.map_target hy
  have hnt : ¬ (F z 2 = 0 ∧ F z 3 = 0) :=
    chartTransition_off_axis G C D z hz hy hn
  have hp : normalChartPoint G D (F z) hzt hnt =
      normalChartPoint G C z hz hn := by
    apply Subtype.ext
    exact D.chart.right_inv hy
  change M.tensor (normalChartPoint G D (F z) hzt hnt)
      (inclusionDerivativeInverse G (normalChartPoint G D (F z) hzt hnt)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) D.chart (F z) (fderiv ℝ F z v)))
      (inclusionDerivativeInverse G (normalChartPoint G D (F z) hzt hnt)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) D.chart (F z) (fderiv ℝ F z w))) =
    M.tensor (normalChartPoint G C z hz hn)
      (inclusionDerivativeInverse G (normalChartPoint G C z hz hn)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z v))
      (inclusionDerivativeInverse G (normalChartPoint G C z hz hn)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z w))
  rw [hp,chartTransition_chart_derivative G C D z hz hy v,
    chartTransition_chart_derivative G C D z hz hy w]

/-- The exact original cone expression in ONE FIXED original chart, pulled
through an arbitrary actual external chart. The index s stays fixed. -/
theorem fixedOriginalCone_in_externalChart
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (C : AdaptedNormalChart S.completion) (z : Model 4)
    (hz : z ∈ C.chart.source)
    (hy : C.chart z ∈ (S.metricData.normalCharts s).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v w : Model 4) :
    let F := chartTransition S.completion C (S.metricData.normalCharts s)
    coneTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
        chartMetricValue S.completion S.metricData.metric C z hz hn v w := by
  let D := S.metricData.normalCharts s
  let F := chartTransition S.completion C D
  have hzt : F z ∈ D.chart.source := D.chart.map_target hy
  have hnt : ¬ (F z 2 = 0 ∧ F z 3 = 0) :=
    chartTransition_off_axis S.completion C D z hz hy hn
  have hcone := hS.metric.2.1.2.2 s (F z) hzt hnt
    (fderiv ℝ F z v) (fderiv ℝ F z w)
  exact hcone.symm.trans
    (chartMetricValue_transition S.completion S.metricData.metric C D z hz hy hn v w)

/-- Actual source velocity of the original arclength/time/normal partial
coordinate map; no unit-speed tangent is assigned in its place. -/
def uniformEndSourceVelocity (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) (z v : Model 4) :
    TangentSpace endTubeModel (model4EndSourcePartial L c t z) :=
  mfderiv 𝓘(ℝ,Model 4) endTubeModel (model4EndSourcePartial L c t) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)

/-- The actual canonical chart's off-axis source point lies in the original
punctured tube domain. The domain is proved from the exact chart source. -/
def uniformEndPuncturedSource (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (uniformEndNormalChart G side c t).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    nativeTubeSourceOpen (endKnot (K := K) side) := by
  refine ⟨(model4EndSourcePartial (endKnot (K := K) side) c t z).1,⟨?_,?_⟩⟩
  · change ‖(model4EndSourcePartial (endKnot (K := K) side) c t z).1.2‖ <
      tubeRadius (endKnot (K := K) side)
    rw [model4EndSourcePartial_normal,← original_normalRadius_eq_norm]
    exact ((uniformEndNormalChart_source_iff G side c t z).mp hz).2.2
  · change (model4EndSourcePartial (endKnot (K := K) side) c t z).1.2 ≠ 0
    rw [model4EndSourcePartial_normal]
    exact fun h => hn ((endNormalCoordinates_zero_iff z).mp h)

/-- The literal original metric in the external canonical chart. The actual
time threshold and the original inner cone radius are retained verbatim. -/
theorem uniformEndChart_metric
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t z).2.val)
    (hr : normalRadius z ≤ innerRadius (endKnot (K := K) side)) (v w : Model 4) :
    let q := model4EndSourcePartial (endKnot (K := K) side) c t z
    let V := uniformEndSourceVelocity (endKnot (K := K) side) c t z v
    let W := uniformEndSourceVelocity (endKnot (K := K) side) c t z w
    chartMetricValue S.completion S.metricData.metric
      (uniformEndNormalChart S.completion side c t) z hz hn v w =
        V.2 * W.2 + tubeProductConeTensor (endKnot (K := K) side) (nu : ℝ)
          q.1 V.1 W.1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let L := endKnot (K := K) side
  let P := model4EndSourcePartial L c t
  let C := uniformEndNormalChart S.completion side c t
  let q := P z
  let x := uniformEndPuncturedSource S.completion side c t z hz hn
  have hzP : z ∈ P.source := by
    change z ∈ P.source ∧ P z ∈
      (NativeCanonicalEndUniformTube.uniformEndDiffeomorph S.completion side).source at hz
    exact hz.1
  have hP := P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hzP)
  have he : endTube d side ∘ P = C.chart :=
    funext (fun y => (uniformEndNormalChart_apply S.completion side c t y).symm)
  have hd (a : Model 4) :
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z a =
        mfderiv endTubeModel (𝓡 4) (endTube d side) q
          (uniformEndSourceVelocity L c t z a) := by
    have hc := mfderiv_comp_apply z
      ((endTube_smooth S.completion side q).mdifferentiableAt (by simp))
      (hP.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm a)
    rw [he] at hc
    exact hc
  have hx : ‖x.1.2‖ ≤ innerRadius L := by
    change ‖(P z).1.2‖ ≤ innerRadius L
    rw [model4EndSourcePartial_normal,← original_normalRadius_eq_norm]
    exact hr
  have hm := original_metric_on_actual_endTube S hS side x q.2 ht hx
    (uniformEndSourceVelocity L c t z v) (uniformEndSourceVelocity L c t z w)
  change S.metricData.metric.tensor
      (nativeEndTubePoint S.completion side x q.2)
      (inclusionDerivativeInverse S.completion (nativeEndTubePoint S.completion side x q.2)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z v))
      (inclusionDerivativeInverse S.completion (nativeEndTubePoint S.completion side x q.2)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z w)) = _
  rw [hd v,hd w]
  exact hm

/-- Actual tensor comparison between an EXTERNAL canonical chart and ONE
fixed original chart. This does not invoke NormalConnectionCompatibility. -/
theorem fixedOriginalCone_in_uniformEndChart
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (z : Model 4)
    (hz : z ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart z ∈
      (S.metricData.normalCharts s).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t z).2.val)
    (hr : normalRadius z ≤ innerRadius (endKnot (K := K) side)) (v w : Model 4) :
    let C := uniformEndNormalChart S.completion side c t
    let F := chartTransition S.completion C (S.metricData.normalCharts s)
    let q := model4EndSourcePartial (endKnot (K := K) side) c t z
    let V := uniformEndSourceVelocity (endKnot (K := K) side) c t z v
    let W := uniformEndSourceVelocity (endKnot (K := K) side) c t z w
    coneTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
        V.2 * W.2 + tubeProductConeTensor (endKnot (K := K) side) (nu : ℝ)
          q.1 V.1 W.1 := by
  exact (fixedOriginalCone_in_externalChart S hS s
    (uniformEndNormalChart S.completion side c t) z hz hy hn v w).trans
      (uniformEndChart_metric S hS side c t z hz hn ht hr v w)

/-- The fixed ORIGINAL connection coefficient is exactly determined by the
actual product-end metric after the actual inverse coordinate change.
The chart index s is fixed for every derivative and every ray evaluation.
No zero coefficient, desired frame rate, or curvature statement is assumed. -/
theorem fixedOriginalConnection_from_uniformEndChart
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x v : Model 2) (r : ℝ) (hr : r ≠ 0)
    (hz : normalRay x r ∈ (S.metricData.normalCharts s).chart.source)
    (hy : (S.metricData.normalCharts s).chart (normalRay x r) ∈
      (uniformEndNormalChart S.completion side c t).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t
      (chartTransition S.completion (S.metricData.normalCharts s)
        (uniformEndNormalChart S.completion side c t) (normalRay x r))).2.val)
    (hR : normalRadius
      (chartTransition S.completion (S.metricData.normalCharts s)
        (uniformEndNormalChart S.completion side c t) (normalRay x r)) ≤
      innerRadius (endKnot (K := K) side)) :
    let C := uniformEndNormalChart S.completion side c t
    let F := chartTransition S.completion (S.metricData.normalCharts s) C
    let y := F (normalRay x r)
    let q := model4EndSourcePartial (endKnot (K := K) side) c t y
    let V := uniformEndSourceVelocity (endKnot (K := K) side) c t y
      (fderiv ℝ F (normalRay x r) (axisCoordinates v))
    let W := uniformEndSourceVelocity (endKnot (K := K) side) c t y
      (fderiv ℝ F (normalRay x r) (rayAngularVector r))
    S.metricData.normalConnections s x v = ((nu : ℝ)^2 / r^2) *
      (V.2 * W.2 + tubeProductConeTensor (endKnot (K := K) side) (nu : ℝ)
        q.1 V.1 W.1) := by
  let D := S.metricData.normalCharts s
  let C := uniformEndNormalChart S.completion side c t
  let F := chartTransition S.completion D C
  let z := normalRay x r
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := normalRay_off_axis x r hr
  have hzC : F z ∈ C.chart.source := C.chart.map_target hy
  have hnC : ¬ (F z 2 = 0 ∧ F z 3 = 0) :=
    chartTransition_off_axis S.completion D C z hz hy hn
  have hcoeff := original_normalConnection_from_metric S hS s x v r hr hz
  have hchange := chartMetricValue_transition S.completion S.metricData.metric
    D C z hz hy hn (axisCoordinates v) (rayAngularVector r)
  have hend := uniformEndChart_metric S hS side c t (F z) hzC hnC ht hR
    (fderiv ℝ F z (axisCoordinates v)) (fderiv ℝ F z (rayAngularVector r))
  exact hcoeff.trans (congrArg (fun a : ℝ => ((nu : ℝ)^2 / r^2) * a)
    (hchange.symm.trans hend))

end KnotHolonomy.ContractRevision20261025.NativeFixedOriginalEndMetricTransition
