import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalCompactPartition
import Mathlib.MeasureTheory.Measure.WithDensity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
variable {M : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {S : Set M} {J : Finset S} {P : S → CompactChartPatch A}
variable (Q : PhysicalPartition J P) (μ : Measure M)

theorem weight_measurable (a : J) : Measurable (Q.weight a) :=
  (continuous_of_chartwise (fun j => (Q.smooth a j).continuousOn)).measurable

theorem independent_lintegral_partition (hS : MeasurableSet S) (f : M → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(μ.restrict S) =
      ∑ a : J, ∫⁻ p, ENNReal.ofReal (Q.weight a p) * f p ∂(μ.restrict S) := by
  let G := fun (a : J) (p : M) => ENNReal.ofReal (Q.weight a p) * f p
  have hG (a : J) : Measurable (G a) := (weight_measurable Q a).ennreal_ofReal.mul hf
  change _ = ∑ a : J, ∫⁻ p, G a p ∂(μ.restrict S)
  rw [← lintegral_finset_sum Finset.univ (fun a _ => hG a)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ) hS] with p hp
  change f p = ∑ a : J, ENNReal.ofReal (Q.weight a p) * f p
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun a _ => Q.nonneg a p),Q.unity p hp,ENNReal.ofReal_one,one_mul]

def partitionedMeasure (a : J) : Measure M :=
  (μ.restrict S).withDensity (fun p => ENNReal.ofReal (Q.weight a p))

theorem independent_measure_partition (hS : MeasurableSet S) :
    μ.restrict S = ∑ a : J, partitionedMeasure Q μ a := by
  ext T hT
  rw [Measure.finset_sum_apply]
  have h := independent_lintegral_partition Q μ hS (T.indicator (fun _ => (1:ℝ≥0∞)))
    (measurable_const.indicator hT)
  rw [lintegral_indicator hT,lintegral_one,Measure.restrict_apply_univ] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [partitionedMeasure,withDensity_apply _ hT,← lintegral_indicator hT]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ T <;> simp [hx]

theorem partitionedMeasure_off (a : J) :
    partitionedMeasure Q μ a (patchSupportBound (P a.val))ᶜ = 0 := by
  have hm := (patchSupportBound_compact (P a.val)).isClosed.measurableSet.compl
  rw [partitionedMeasure,withDensity_apply _ hm]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (μ := μ.restrict S) hm] with x hx
  simp only [Pi.zero_apply,Q.off a x hx,ENNReal.ofReal_zero]
#print axioms independent_measure_partition
#print axioms partitionedMeasure_off
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
