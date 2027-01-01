import KnotHolonomy.ContractRevision20261109.SourceIntrinsicChartJacobian

/-! The actual chart-coordinate derivative and metric density of a
smooth metric isometry. All maps retain the original corner model,
including its boundary; no axis projection is differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceMetricIsometryChart
open SourceChartMetricDensity SourceMetricChartCoefficients
open SourcePositiveMetricGram SourceMetricDensityPullback SourceIntrinsicChartJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricIsometryChart (f : M ≃ₜ M) (p q : M) : H → H :=
  (chartAt H q) ∘ f ∘ (chartAt H p).symm

theorem metricIsometryChart_target (f : M ≃ₜ M) (p q : M) (z : H)
    (hq : f ((chartAt H p).symm z)∈(chartAt H q).source) :
    metricIsometryChart f p q z∈(chartAt H q).target := (chartAt H q).map_source hq

theorem metricIsometryChart_derivative (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (p q : M) (z : H) (hp : z∈(chartAt H p).target)
    (hq : f ((chartAt H p).symm z)∈(chartAt H q).source) :
    (mfderiv I I (chartAt H q).symm (metricIsometryChart f p q z)).comp
      (mfderiv I I (metricIsometryChart f p q) z)=
        (mfderiv I I f ((chartAt H p).symm z)).comp (mfderiv I I (chartAt H p).symm z) := by
  have hps := (contMDiffOn_chart_symm (I := I) (x := p) (n := ∞)).contMDiffAt
    ((chartAt H p).open_target.mem_nhds hp)
  have hfp := (hf ((chartAt H p).symm z)).comp z hps
  have hqs := (contMDiffOn_chart (I := I) (x := q) (n := ∞)).contMDiffAt
    ((chartAt H q).open_source.mem_nhds hq)
  have hqi := (contMDiffOn_chart_symm (I := I) (x := q) (n := ∞)).contMDiffAt
    ((chartAt H q).open_target.mem_nhds (metricIsometryChart_target f p q z hq))
  have hF : ContMDiffAt I I ∞ (metricIsometryChart f p q) z := hqs.comp z hfp
  have hn : ∀ᶠ w in 𝓝 z,f ((chartAt H p).symm w)∈(chartAt H q).source :=
    hfp.continuousAt.eventually ((chartAt H q).open_source.mem_nhds hq)
  have he : ((chartAt H q).symm ∘ metricIsometryChart f p q)=ᶠ[𝓝 z]f ∘ (chartAt H p).symm := by
    filter_upwards [hn] with w hw
    exact (chartAt H q).left_inv hw
  have hd := he.mfderiv_eq (I := I) (I' := I)
  rw [mfderiv_comp z (hqi.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),
    mfderiv_comp z ((hf _).mdifferentiableAt (by simp)) (hps.mdifferentiableAt (by simp))] at hd
  exact hd

theorem metricChartTensor_isometry (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z,∀ u v:TangentSpace I z,
      g (f z) (mfderiv I I f z u) (mfderiv I I f z v)=g z u v)
    (p q : M) (z : H) (hp : z∈(chartAt H p).target)
    (hq : f ((chartAt H p).symm z)∈(chartAt H q).source) :
    metricChartTensor I g p z=
      metricLinearPullback (E := E) (mfderiv I I (metricIsometryChart f p q) z)
        (metricChartTensor I g q (metricIsometryChart f p q z)) := by
  have hd := metricIsometryChart_derivative I f hf p q z hp hq
  have hb : (chartAt H q).symm (metricIsometryChart f p q z)=f ((chartAt H p).symm z) :=
    (chartAt H q).left_inv hq
  ext u v
  change g ((chartAt H p).symm z) (mfderiv I I (chartAt H p).symm z u)
      (mfderiv I I (chartAt H p).symm z v)=
    g ((chartAt H q).symm (metricIsometryChart f p q z))
      (mfderiv I I (chartAt H q).symm (metricIsometryChart f p q z)
        (mfderiv I I (metricIsometryChart f p q) z u))
      (mfderiv I I (chartAt H q).symm (metricIsometryChart f p q z)
        (mfderiv I I (metricIsometryChart f p q) z v))
  rw [hb,←hg ((chartAt H p).symm z)]
  exact congrArg₂ (fun a b : E => g (f ((chartAt H p).symm z)) a b)
    (congrArg (fun L : E →L[ℝ] E => L u) hd).symm
    (congrArg (fun L : E →L[ℝ] E => L v) hd).symm

theorem chartMetricDensity_isometry (b : Module.Basis ι ℝ E)
    (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z,∀ u v:TangentSpace I z,
      g (f z) (mfderiv I I f z u) (mfderiv I I f z v)=g z u v)
    (p q : M) (z : H) (hp : z∈(chartAt H p).target)
    (hq : f ((chartAt H p).symm z)∈(chartAt H q).source) :
    chartMetricDensity I b g p z=
      |LinearMap.det (modelCoordinateDerivative I (metricIsometryChart f p q) z).toLinearMap| *
        chartMetricDensity I b g q (metricIsometryChart f p q z) := by
  calc
    chartMetricDensity I b g p z=
      |(metricBasisMatrix b (mfderiv I I (metricIsometryChart f p q) z)).det| *
        chartMetricDensity I b g q (metricIsometryChart f p q z) := by
          unfold chartMetricDensity
          rw [metricChartTensor_isometry I f hf g hg p q z hp hq,metricDensity_linearPullback]
    _=|(metricBasisMatrix b (modelCoordinateDerivative I (metricIsometryChart f p q) z)).det| *
        chartMetricDensity I b g q (metricIsometryChart f p q z) := rfl
    _=_ := congrArg (fun r : ℝ => |r| * chartMetricDensity I b g q (metricIsometryChart f p q z))
      (metricBasisMatrix_det b (modelCoordinateDerivative I (metricIsometryChart f p q) z))

#print axioms chartMetricDensity_isometry
end KnotHolonomy.ContractRevision20261109.SourceMetricIsometryChart
