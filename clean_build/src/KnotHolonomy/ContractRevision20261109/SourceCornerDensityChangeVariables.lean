import KnotHolonomy.ContractRevision20261109.SourceCornerChartOverlap

/-! Change of variables on the actual full corner-chart overlap. The
Lebesgue/haar input, within derivative and injectivity are all tied to
that same overlap; no axis or boundary point is deleted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory MeasureTheory.Measure
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerDensityChangeVariables
open SourceChartMetricDensity SourceChartDensityTransition SourceIntrinsicChartJacobian
open SourceCornerModelDerivative SourceCornerChartOverlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem cornerChart_jacobian_map (p q : M) :
    Measure.map (cornerChartMap I p q)
      ((μ.restrict (cornerChartDomain I p q)).withDensity
        (fun w => ENNReal.ofReal |(cornerChartDerivative I p q w).toLinearMap.det|))=
      μ.restrict (cornerChartDomain I q p) := by
  have h := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar μ
    (cornerChartDomain_measurable I p q).nullMeasurableSet
    (cornerChart_hasFDerivWithinAt I p q) (cornerChartMap_injOn I p q)
  simpa only [cornerChartMap_image] using h

theorem cornerChart_lintegral_transition (p q : M) (f : E → ℝ≥0∞) :
    (∫⁻ w in cornerChartDomain I q p,f w ∂μ)=
      ∫⁻ w in cornerChartDomain I p q,
        ENNReal.ofReal |(cornerChartDerivative I p q w).toLinearMap.det| *
          f (cornerChartMap I p q w) ∂μ := by
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (cornerChartDomain_measurable I p q) (cornerChart_hasFDerivWithinAt I p q)
    (cornerChartMap_injOn I p q) f
  simpa only [cornerChartMap_image] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cornerChart_metric_density_lintegral (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p q : M) (f : M → ℝ≥0∞) :
    (∫⁻ w in cornerChartDomain I q p,
      ENNReal.ofReal (chartMetricDensity I b g q (I.symm w)) *
        f ((chartAt H q).symm (I.symm w)) ∂μ)=
    ∫⁻ w in cornerChartDomain I p q,
      ENNReal.ofReal (chartMetricDensity I b g p (I.symm w)) *
        f ((chartAt H p).symm (I.symm w)) ∂μ := by
  rw [cornerChart_lintegral_transition I μ p q]
  apply setLIntegral_congr_fun (cornerChartDomain_measurable I p q)
  rintro w ⟨z,hz,rfl⟩
  simp only [cornerChartMap_at_model,ModelWithCorners.left_inv,cornerChartDerivative]
  have hb : (chartAt H q).symm (metricChartTransition p q z)=(chartAt H p).symm z :=
    (chartAt H q).left_inv hz.2
  have hd := chartMetricDensity_intrinsic_transition I b g p q z hz.1 hz.2
  rw [hb,hd,ENNReal.ofReal_mul (abs_nonneg _)]
  exact (mul_assoc _ _ _).symm

#print axioms cornerChart_jacobian_map
#print axioms cornerChart_metric_density_lintegral
end KnotHolonomy.ContractRevision20261109.SourceCornerDensityChangeVariables
