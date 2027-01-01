import P053DeckPhysicalAdjoint
import P053NormalizedChartDensity

/-! Integral and integrability readback for the same physical native chart
measure, with its one chart-order divisor and its actual metric Gram. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open MeasureTheory Set
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.DeckPhysicalMeasure
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A) (i : A.Chart)

theorem density_normalized (z : A.Model) :
    density A g i z = NormalizedChartDensity.density g i z := rfl

private theorem densityNN_aemeasurable :
    AEMeasurable (fun z => Real.toNNReal (density A g i z)) (volume.restrict (A.domain i)) :=
  (continuous_real_toNNReal.comp_continuousOn (density_continuous A g i)).aemeasurable
    (A.domain_open i).measurableSet

theorem integral_chartMeasure (f : A.Model → ℝ) :
    (∫ z, f z ∂chartMeasure A g i) = ∫ z in A.domain i, density A g i z * f z := by
  have h := integral_withDensity_eq_integral_smul₀ (densityNN_aemeasurable A g i) f
  change (∫ z, f z ∂chartMeasure A g i) =
    ∫ z in A.domain i, (Real.toNNReal (density A g i z) : ℝ) * f z at h
  simpa only [Real.coe_toNNReal _ (density_nonneg A g i _)] using h

theorem integrable_chartMeasure_iff (f : A.Model → ℝ) :
    Integrable f (chartMeasure A g i) ↔
      Integrable (fun z => density A g i z * f z) (volume.restrict (A.domain i)) := by
  have h := integrable_withDensity_iff_integrable_smul₀ (densityNN_aemeasurable A g i) (g := f)
  change Integrable f (chartMeasure A g i) ↔
    Integrable (fun z => (Real.toNNReal (density A g i z) : ℝ) * f z)
      (volume.restrict (A.domain i)) at h
  simpa only [Real.coe_toNNReal _ (density_nonneg A g i _)] using h

#print axioms integral_chartMeasure
#print axioms integrable_chartMeasure_iff
end P053.DeckPhysicalMeasure
