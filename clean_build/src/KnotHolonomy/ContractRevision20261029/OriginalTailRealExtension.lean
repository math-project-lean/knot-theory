import KnotHolonomy.ContractRevision20261029.PositiveTimeWeakIntegration
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Zero extension of the original t>1 positive-time measure to real
time. This is an exact measure conversion of the same coefficients,
not a changed end or an extra boundary condition. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory

namespace KnotHolonomy.ContractRevision20261029.OriginalTailRealExtension
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open PositiveTimeWeakIntegration ActualWeakEndBandTime

def originalTailExtension (f : Completion.PositiveTime → ℝ) (t : ℝ) : ℝ :=
  if ht : 1 < t then f ⟨t,lt_trans zero_lt_one ht⟩ else 0

theorem originalTailExtension_zero (f : Completion.PositiveTime → ℝ)
    (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : originalTailExtension f t = 0 := by
  simp only [originalTailExtension,mem_Ioi] at *
  exact dite_eq_right ht

theorem originalTailExtension_ae (f : Completion.PositiveTime → ℝ) :
    (fun t : Completion.PositiveTime => originalTailExtension f t.val) =ᵐ[nativeEndTailTimeMeasure] f := by
  filter_upwards [nativeEndTailTime_gt_one] with t ht
  simp only [originalTailExtension,dite_eq_left ht]

theorem originalTailExtension_memLp_two (f : Completion.PositiveTime → ℝ)
    (hf : MemLp f 2 nativeEndTailTimeMeasure) :
    MemLp (originalTailExtension f) 2 volume := by
  have hm : MemLp (fun t : Completion.PositiveTime => originalTailExtension f t.val)
      2 nativeEndTailTimeMeasure := (memLp_congr_ae (originalTailExtension_ae f).symm).mp hf
  have hres : MemLp (originalTailExtension f) 2 ((volume : Measure ℝ).restrict (Ioi 1)) := by
    rw [← nativeEndTailTimeMeasure_map]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff.mpr hm
  have hi := (memLp_indicator_iff_restrict (f := originalTailExtension f) measurableSet_Ioi).mpr hres
  have he : (Ioi (1 : ℝ)).indicator (originalTailExtension f) = originalTailExtension f := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht,originalTailExtension_zero f t ht]
  rwa [he] at hi

theorem originalTailExtension_integrable (f : Completion.PositiveTime → ℝ)
    (hf : Integrable f nativeEndTailTimeMeasure) : Integrable (originalTailExtension f) :=
  positiveTimeTail_integrable _ (originalTailExtension_zero f)
    (hf.congr (originalTailExtension_ae f).symm)

theorem originalTailExtension_integral_mul (f : Completion.PositiveTime → ℝ) (g : ℝ → ℝ) :
    (∫ t : ℝ, originalTailExtension f t * g t) =
      ∫ t : Completion.PositiveTime, f t * g t.val ∂nativeEndTailTimeMeasure := by
  rw [← positiveTimeTail_integral (fun t => originalTailExtension f t * g t)
    (fun t ht => by rw [originalTailExtension_zero f t ht,zero_mul])]
  apply integral_congr_ae
  filter_upwards [originalTailExtension_ae f] with t ht
  rw [ht]

#print axioms originalTailExtension_memLp_two
#print axioms originalTailExtension_integrable
#print axioms originalTailExtension_integral_mul
end KnotHolonomy.ContractRevision20261029.OriginalTailRealExtension
end
