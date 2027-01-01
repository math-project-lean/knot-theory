import KnotHolonomy.ContractRevision20261109.SourceMetricChartCoefficients
import KnotHolonomy.ContractRevision20261109.SourceSmoothMetricDensity

/-! Positive smooth chart densities of the SAME metric tensor. These are
coordinate densities; a global volume measure is a separate construction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceChartMetricDensity
open SourceMetricChartCoefficients SourcePositiveMetricGram SourceSmoothMetricDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricChartTensor
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (z : H) : E →L[ℝ] E →L[ℝ] ℝ :=
  let D := mfderiv I I (chartAt H p).symm z
  (D.precomp ℝ).comp ((g ((chartAt H p).symm z)).comp D)

theorem metricChartTensor_apply
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (z : H) (u v : E) :
    metricChartTensor I g p z u v=metricChartCoefficient I g p u v z := rfl

def chartMetricDensity
    (b : Module.Basis ι ℝ E)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (z : H) : ℝ := metricDensity b (metricChartTensor I g p z)

theorem metricChartTensor_symmetric
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hs : ∀ z u v,g z u v=g z v u) (p : M) (z : H) (u v : E) :
    metricChartTensor I g p z u v=metricChartTensor I g p z v u :=
  hs _ _ _

theorem metricChartTensor_positive
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hp : ∀ z,∀ u:TangentSpace I z,u≠0→0<g z u u) (p : M) (z : H)
    (hz : z∈(chartAt H p).target) (u:E) (hu:u≠0) :
    0<metricChartTensor I g p z u u := metricChartCoefficient_positive I g hp p z hz u hu

theorem chartMetricDensity_positive (b : Module.Basis ι ℝ E)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hs : ∀ z u v,g z u v=g z v u)
    (hp : ∀ z,∀ u:TangentSpace I z,u≠0→0<g z u u) (p : M) (z : H)
    (hz : z∈(chartAt H p).target) : 0<chartMetricDensity I b g p z :=
  metricDensity_pos b _ (metricChartTensor_symmetric I g hs p z)
    (metricChartTensor_positive I g hp p z hz)

theorem chartMetricDensity_smooth (b : Module.Basis ι ℝ E)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hs : ∀ z u v,g z u v=g z v u)
    (hp : ∀ z,∀ u:TangentSpace I z,u≠0→0<g z u u)
    (hQ : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M=>g z.proj z.2 z.2)) (p : M) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (chartMetricDensity I b g p) (chartAt H p).target := by
  apply positive_det_density_smooth_on I (chartAt H p).target
    (fun z=>metricGram b (metricChartTensor I g p z))
  · intro i j
    exact metricChartCoefficient_smooth I g hs hQ p (b i) (b j)
  · intro z hz
    exact metricGram_det_pos b _ (metricChartTensor_symmetric I g hs p z)
      (metricChartTensor_positive I g hp p z hz)

theorem chartMetricDensity_eq_of_at (b : Module.Basis ι ℝ E)
    (g h : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (z : H) (he:g ((chartAt H p).symm z)=h ((chartAt H p).symm z)) :
    chartMetricDensity I b g p z=chartMetricDensity I b h p z := by
  unfold chartMetricDensity metricChartTensor
  rw [he]

#print axioms chartMetricDensity_positive
#print axioms chartMetricDensity_smooth
end KnotHolonomy.ContractRevision20261109.SourceChartMetricDensity
