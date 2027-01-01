import KnotHolonomy.ContractRevision20261109.SourceCornerDensityChangeVariables
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Local measures from the actual full corner-chart densities. Global
chart inverses are only asserted measurable for the restricted measure
on their actual chart target. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
open SourceChartMetricDensity SourceCornerChartOverlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cornerChartTarget (p : M) : Set E := I '' (chartAt H p).target

def cornerChartPoint (p : M) (w : E) : M := (chartAt H p).symm (I.symm w)

def cornerChartDensity (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (w : E) : ℝ≥0∞ := ENNReal.ofReal (chartMetricDensity I b g p (I.symm w))

theorem cornerChartTarget_measurable (p : M) : MeasurableSet (cornerChartTarget I p) := by
  rw [cornerChartTarget,I.image_eq]
  exact ((chartAt H p).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

theorem cornerChartPoint_continuousOn (p : M) :
    ContinuousOn (cornerChartPoint I p) (cornerChartTarget I p) := by
  apply (chartAt H p).continuousOn_symm.comp I.continuous_symm.continuousOn
  rintro w ⟨z,hz,rfl⟩
  simpa only [ModelWithCorners.left_inv] using hz

theorem cornerChartPoint_mem_source (p : M) {w : E} (hw : w∈cornerChartTarget I p) :
    cornerChartPoint I p w∈(chartAt H p).source := by
  rcases hw with ⟨z,hz,rfl⟩
  simpa only [cornerChartPoint,ModelWithCorners.left_inv] using (chartAt H p).map_target hz

theorem cornerChartDomain_eq (p q : M) :
    cornerChartDomain I p q=cornerChartTarget I p ∩
      (cornerChartPoint I p) ⁻¹' (chartAt H q).source := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨z,hz.1,rfl⟩,?_⟩
    simpa only [mem_preimage,cornerChartPoint,ModelWithCorners.left_inv] using hz.2
  · rintro ⟨⟨z,hz,rfl⟩,hq⟩
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    simpa only [mem_preimage,cornerChartPoint,ModelWithCorners.left_inv] using hq

theorem cornerChartDensity_continuousOn (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (hrho : ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target) :
    ContinuousOn (cornerChartDensity I b g p) (cornerChartTarget I p) := by
  apply ENNReal.continuous_ofReal.comp_continuousOn
  apply hrho.comp I.continuous_symm.continuousOn
  rintro w ⟨z,hz,rfl⟩
  simpa only [ModelWithCorners.left_inv] using hz

variable (μ : Measure E)

def cornerChartMeasure (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) : Measure M :=
  Measure.map (cornerChartPoint I p)
    ((μ.restrict (cornerChartTarget I p)).withDensity (cornerChartDensity I b g p))

theorem cornerChartPoint_aemeasurable (p : M) :
    AEMeasurable (cornerChartPoint I p) (μ.restrict (cornerChartTarget I p)) :=
  (cornerChartPoint_continuousOn I p).aemeasurable (cornerChartTarget_measurable I p)

theorem cornerChartMeasure_lintegral (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (hrho : ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (f : M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂cornerChartMeasure I μ b g p)=
      ∫⁻ w in cornerChartTarget I p,cornerChartDensity I b g p w * f (cornerChartPoint I p w) ∂μ := by
  have hi := cornerChartPoint_aemeasurable I μ p
  have hid := hi.mono_ac
    (withDensity_absolutelyContinuous (μ.restrict (cornerChartTarget I p)) (cornerChartDensity I b g p))
  rw [cornerChartMeasure,lintegral_map' hf.aemeasurable hid]
  exact lintegral_withDensity_eq_lintegral_mul₀
    ((cornerChartDensity_continuousOn I b g p hrho).aemeasurable (cornerChartTarget_measurable I p))
    (hf.comp_aemeasurable hi)

#print axioms cornerChartMeasure_lintegral
end KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
