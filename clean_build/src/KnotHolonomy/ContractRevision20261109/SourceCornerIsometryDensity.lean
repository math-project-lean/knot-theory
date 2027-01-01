import KnotHolonomy.ContractRevision20261109.SourceCornerIsometryCoordinates

/-! Change of variables for the actual full corner-coordinate map of a
metric isometry. The same metric gives its density Jacobian, so no
independent measure-preservation premise is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory MeasureTheory.Measure
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerIsometryDensity
open SourceChartMetricDensity SourceMetricIsometryChart SourceIntrinsicChartJacobian
open SourceCornerModelDerivative SourceCornerIsometryCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem cornerIsometry_lintegral_transition (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (p q : M) (h : E → ℝ≥0∞) :
    (∫⁻ w in cornerIsometryDomain I f.symm q p,h w ∂μ)=
      ∫⁻ w in cornerIsometryDomain I f p q,
        ENNReal.ofReal |(cornerIsometryDerivative I f p q w).toLinearMap.det| *
          h (cornerIsometryMap I f p q w) ∂μ := by
  have he := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (cornerIsometryDomain_measurable I f p q) (cornerIsometry_hasFDerivWithinAt I f hf p q)
    (cornerIsometryMap_injOn I f p q) h
  simpa only [cornerIsometryMap_image] using he

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cornerIsometry_metric_density_lintegral (b : Module.Basis ι ℝ E)
    (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z,∀ u v:TangentSpace I z,
      g (f z) (mfderiv I I f z u) (mfderiv I I f z v)=g z u v)
    (p q : M) (h : M → ℝ≥0∞) :
    (∫⁻ w in cornerIsometryDomain I f.symm q p,
      ENNReal.ofReal (chartMetricDensity I b g q (I.symm w)) *
        h ((chartAt H q).symm (I.symm w)) ∂μ)=
    ∫⁻ w in cornerIsometryDomain I f p q,
      ENNReal.ofReal (chartMetricDensity I b g p (I.symm w)) *
        h (f ((chartAt H p).symm (I.symm w))) ∂μ := by
  rw [cornerIsometry_lintegral_transition I μ f hf p q]
  apply setLIntegral_congr_fun (cornerIsometryDomain_measurable I f p q)
  rintro w ⟨z,hz,rfl⟩
  simp only [cornerIsometryMap_at_model,ModelWithCorners.left_inv,cornerIsometryDerivative]
  have hb : (chartAt H q).symm (metricIsometryChart f p q z)=f ((chartAt H p).symm z) :=
    (chartAt H q).left_inv hz.2
  have hd := chartMetricDensity_isometry I b f hf g hg p q z hz.1 hz.2
  rw [hb,hd,ENNReal.ofReal_mul (abs_nonneg _)]
  exact (mul_assoc _ _ _).symm

#print axioms cornerIsometry_metric_density_lintegral
end KnotHolonomy.ContractRevision20261109.SourceCornerIsometryDensity
