import KnotHolonomy.ContractRevision20261109.SourceChartMetricDensity
import KnotHolonomy.ContractRevision20261109.SourceMetricDensityPullback

/-! The actual chart-transition derivative and density law of the SAME
metric on a manifold with corners. The full half-space domain remains in
the statement, including boundary points. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceChartDensityTransition
open SourceChartMetricDensity SourceMetricChartCoefficients
open SourcePositiveMetricGram SourceMetricDensityPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricChartTransition (p q : M) : H → H :=
  (chartAt H q) ∘ (chartAt H p).symm

theorem metricChartTransition_target (p q : M) (z : H)
    (hq : (chartAt H p).symm z∈(chartAt H q).source) :
    metricChartTransition p q z∈(chartAt H q).target := (chartAt H q).map_source hq

theorem metricChartTransition_derivative (p q : M) (z : H)
    (hp : z∈(chartAt H p).target) (hq : (chartAt H p).symm z∈(chartAt H q).source) :
    (mfderiv I I (chartAt H q).symm (metricChartTransition p q z)).comp
      (mfderiv I I (metricChartTransition p q) z)=mfderiv I I (chartAt H p).symm z := by
  have hps := (contMDiffOn_chart_symm (I := I) (x := p) (n := ∞)).contMDiffAt
    ((chartAt H p).open_target.mem_nhds hp)
  have hqs := (contMDiffOn_chart (I := I) (x := q) (n := ∞)).contMDiffAt
    ((chartAt H q).open_source.mem_nhds hq)
  have hqi := (contMDiffOn_chart_symm (I := I) (x := q) (n := ∞)).contMDiffAt
    ((chartAt H q).open_target.mem_nhds (metricChartTransition_target p q z hq))
  have hF : ContMDiffAt I I ∞ (metricChartTransition p q) z := hqs.comp z hps
  have hn : ∀ᶠ w in 𝓝 z,(chartAt H p).symm w∈(chartAt H q).source :=
    hps.continuousAt.eventually ((chartAt H q).open_source.mem_nhds hq)
  have he : ((chartAt H q).symm ∘ metricChartTransition p q)=ᶠ[𝓝 z](chartAt H p).symm := by
    filter_upwards [hn] with w hw
    exact (chartAt H q).left_inv hw
  have hd := he.mfderiv_eq (I := I) (I' := I)
  rw [mfderiv_comp z (hqi.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hd
  exact hd

theorem metricChartTensor_transition
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p q : M) (z : H) (hp : z∈(chartAt H p).target)
    (hq : (chartAt H p).symm z∈(chartAt H q).source) :
    metricChartTensor I g p z=
      metricLinearPullback (E := E) (mfderiv I I (metricChartTransition p q) z)
        (metricChartTensor I g q (metricChartTransition p q z)) := by
  have hd := metricChartTransition_derivative I p q z hp hq
  have hb : (chartAt H q).symm (metricChartTransition p q z)=(chartAt H p).symm z :=
    (chartAt H q).left_inv hq
  ext u v
  change g ((chartAt H p).symm z) (mfderiv I I (chartAt H p).symm z u)
      (mfderiv I I (chartAt H p).symm z v)=
    g ((chartAt H q).symm (metricChartTransition p q z))
      (mfderiv I I (chartAt H q).symm (metricChartTransition p q z)
        (mfderiv I I (metricChartTransition p q) z u))
      (mfderiv I I (chartAt H q).symm (metricChartTransition p q z)
        (mfderiv I I (metricChartTransition p q) z v))
  rw [hb]
  exact congrArg₂ (fun a b : E => g ((chartAt H p).symm z) a b)
    (congrArg (fun L : E →L[ℝ] E => L u) hd).symm
    (congrArg (fun L : E →L[ℝ] E => L v) hd).symm

theorem chartMetricDensity_transition (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p q : M) (z : H) (hp : z∈(chartAt H p).target)
    (hq : (chartAt H p).symm z∈(chartAt H q).source) :
    chartMetricDensity I b g p z=
      |(metricBasisMatrix b (mfderiv I I (metricChartTransition p q) z)).det| *
        chartMetricDensity I b g q (metricChartTransition p q z) := by
  unfold chartMetricDensity
  rw [metricChartTensor_transition I g p q z hp hq,metricDensity_linearPullback]

theorem metricChartTransition_det_ne_zero (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hs : ∀ z u v,g z u v=g z v u)
    (hpos : ∀ z,∀ u:TangentSpace I z,u≠0→0<g z u u)
    (p q : M) (z : H) (hp : z∈(chartAt H p).target)
    (hq : (chartAt H p).symm z∈(chartAt H q).source) :
    (metricBasisMatrix b (mfderiv I I (metricChartTransition p q) z)).det≠0 := by
  intro hzero
  have he := chartMetricDensity_transition I b g p q z hp hq
  rw [hzero,abs_zero,zero_mul] at he
  exact (ne_of_gt (chartMetricDensity_positive I b g hs hpos p z hp)) he

#print axioms chartMetricDensity_transition
#print axioms metricChartTransition_det_ne_zero
end KnotHolonomy.ContractRevision20261109.SourceChartDensityTransition
