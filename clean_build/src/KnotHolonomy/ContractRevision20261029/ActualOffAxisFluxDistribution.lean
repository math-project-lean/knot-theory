import KnotHolonomy.ContractRevision20261029.NormalAxisWeakDivergence
import KnotHolonomy.ContractRevision20261029.ActualLocalFluxDistribution

/-! The original normal-axis removal theorem supplies the full compact
weak equation from the off-axis equation of the SAME finite flux system.
Its local L1 source requirement follows from the actual local L2 source.
Compact localization then gives the exact distribution equation with all
cutoff derivative terms retained. No individual weak derivative or H1
regularity of the unknown is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualOffAxisFluxDistribution
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.NormalAxisWeakDivergence
open KnotHolonomy.ContractRevision20261029.ActualLocalFluxDistribution

variable {ι : Type*} [Fintype ι]

theorem actualOffAxisFlux_full_test
    (U : Set (Model 4)) (flux : ι → Model 4 → ℝ) (source : Model 4 → ℝ)
    (v : ι → Model 4)
    (hf : ∀ i, LocallyL2 U (flux i)) (hs : LocallyL2 U source)
    (hweak : ∀ (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
      (∫ z, source z*test z) = -(∑ i, ∫ z, flux i z*fderiv ℝ test z (v i)))
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hsub : tsupport test ⊆ U) :
    (∫ z, source z*test z) = -(∑ i, ∫ z, flux i z*fderiv ℝ test z (v i)) := by
  classical
  have hs1 (C : Set (Model 4)) (hC : IsCompact C) (hCU : C ⊆ U) :
      MemLp source 1 (volume.restrict C) := by
    letI : IsFiniteMeasure ((volume : Measure (Model 4)).restrict C) :=
      isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
    exact (hs C hC hCU).mono_exponent (by norm_num)
  have hfull := normalAxis_weakSystem_extension U flux v source hf hs1
    (fun test ht hc hsub => by
      simpa only [Finset.sum_neg_distrib] using (hweak test ht hc hsub).symm)
    test htest hc hsub
  simpa only [Finset.sum_neg_distrib] using hfull.symm

/-- The actual off-axis finite weak flux equation extends across the
original codimension-two axis and localizes to a global distribution
identity. The source is chi*source + sum (d chi)*flux, including every
component of the original source and every cutoff term. -/
theorem actualOffAxisFlux_cutoff_distribution
    (U : Set (Model 4)) (flux : ι → Model 4 → ℝ) (source : Model 4 → ℝ)
    (v : ι → Model 4)
    (hf : ∀ i, LocallyL2 U (flux i)) (hs : LocallyL2 U source)
    (hweak : ∀ (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
      (∫ z, source z*test z) = -(∑ i, ∫ z, flux i z*fderiv ℝ test z (v i)))
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hc : HasCompactSupport chi) (hsub : tsupport chi ⊆ U) :
    let hLp := actualLocalFlux_cutoff_memLp U flux source v hf hs chi hchi hc hsub
    (∑ i, ∂_{v i} (nativeRealL2Distribution (fun z => chi z*flux i z) (hLp.1 i))) =
      nativeRealL2Distribution (actualLocalizedFluxSource flux source v chi) hLp.2 := by
  exact actualLocalFlux_cutoff_distribution U flux source v hf hs
    (actualOffAxisFlux_full_test U flux source v hf hs hweak) chi hchi hc hsub

#print axioms actualOffAxisFlux_full_test
#print axioms actualOffAxisFlux_cutoff_distribution
end KnotHolonomy.ContractRevision20261029.ActualOffAxisFluxDistribution
end
