import Mathlib.MeasureTheory.Measure.WithDensity

/-! Finite gluing of genuinely consistent local measures by an actual
measurable partition. The same local measures are recovered exactly. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteDensityMeasureGluing

variable {M A J : Type*} [MeasurableSpace M] [Fintype J]

def finiteDensityMeasure (ν : A → Measure M) (p : J → A) (χ : J → M → ℝ≥0∞) : Measure M :=
  Measure.sum (fun i => (ν (p i)).withDensity (χ i))

theorem finiteDensityMeasure_restrict (ν : A → Measure M) (U : A → Set M)
    (p : J → A) (χ : J → M → ℝ≥0∞) (q : A)
    (hU : ∀ a,MeasurableSet (U a))
    (hχ : ∀ i,Measurable (χ i))
    (hzero : ∀ i z,z∉U (p i)→χ i z=0)
    (hone : ∀ z,∑ i,χ i z=1)
    (hcompat : ∀ i,(ν (p i)).restrict (U q)=(ν q).restrict (U (p i))) :
    (finiteDensityMeasure ν p χ).restrict (U q)=ν q := by
  classical
  rw [finiteDensityMeasure,Measure.restrict_sum _ (hU q)]
  calc
    Measure.sum (fun i => ((ν (p i)).withDensity (χ i)).restrict (U q))=
        Measure.sum (fun i => ((ν q).restrict (U (p i))).withDensity (χ i)) := by
      congr 1
      funext i
      rw [restrict_withDensity (hU q),hcompat i]
    _=Measure.sum (fun i => (ν q).withDensity (χ i)) := by
      congr 1
      funext i
      rw [←withDensity_indicator (hU (p i))]
      congr 1
      funext z
      by_cases hz:z∈U (p i)
      · exact indicator_of_mem hz _
      · simp only [indicator_of_notMem hz,hzero i z hz]
    _=(ν q).withDensity (∑' i,χ i) := (withDensity_tsum hχ).symm
    _=ν q := by
      have he : (∑' i,χ i)=(1 : M → ℝ≥0∞) := by
        funext z
        simpa only [tsum_fintype,Finset.sum_apply,Pi.one_apply] using hone z
      rw [he,withDensity_one]

#print axioms finiteDensityMeasure_restrict
end KnotHolonomy.ContractRevision20261109.SourceFiniteDensityMeasureGluing
