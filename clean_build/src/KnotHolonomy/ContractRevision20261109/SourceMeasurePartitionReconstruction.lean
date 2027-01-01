import KnotHolonomy.ContractRevision20261109.SourceFiniteDensityMeasureGluing

/-! Any measure with the same local restrictions is reconstructed from
the same finite partition, without a finiteness assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceMeasurePartitionReconstruction
open SourceFiniteDensityMeasureGluing

variable {M A J : Type*} [MeasurableSpace M] [Fintype J]

theorem measure_partition_sum_eq (σ : Measure M) (χ : J → M → ℝ≥0∞)
    (hχ : ∀ i,Measurable (χ i)) (hone : ∀ z,∑ i,χ i z=1) :
    Measure.sum (fun i => σ.withDensity (χ i))=σ := by
  classical
  rw [←withDensity_tsum hχ]
  have he : (∑' i,χ i)=(1 : M → ℝ≥0∞) := by
    funext z
    simpa only [tsum_fintype,Finset.sum_apply,Pi.one_apply] using hone z
  rw [he,withDensity_one]

theorem measure_eq_finiteDensityMeasure (σ : Measure M) (ν : A → Measure M)
    (U : A → Set M) (p : J → A) (χ : J → M → ℝ≥0∞)
    (hU : ∀ a,MeasurableSet (U a)) (hχ : ∀ i,Measurable (χ i))
    (hzero : ∀ i z,z∉U (p i)→χ i z=0) (hone : ∀ z,∑ i,χ i z=1)
    (hlocal : ∀ i,σ.restrict (U (p i))=ν (p i)) :
    σ=finiteDensityMeasure ν p χ := by
  classical
  rw [←measure_partition_sum_eq σ χ hχ hone,finiteDensityMeasure]
  congr 1
  funext i
  have hi : (U (p i)).indicator (χ i)=χ i := by
    funext z
    by_cases hz:z∈U (p i)
    · exact indicator_of_mem hz _
    · simp only [indicator_of_notMem hz,hzero i z hz]
  calc
    σ.withDensity (χ i)=(σ.restrict (U (p i))).withDensity (χ i) := by
      rw [←withDensity_indicator (hU (p i)),hi]
    _=(ν (p i)).withDensity (χ i) := congrArg (fun m : Measure M => m.withDensity (χ i)) (hlocal i)

#print axioms measure_eq_finiteDensityMeasure
end KnotHolonomy.ContractRevision20261109.SourceMeasurePartitionReconstruction
