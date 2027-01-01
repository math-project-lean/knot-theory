import KnotHolonomy.ContractRevision20261020.NativeBesselLocalizedRellich
import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanGraphEquivalence

set_option maxHeartbeats 8000000

/-! The original Euclidean weak-derivative graph has compact local value
restriction. The map is the SAME weak graph value, not an unrelated
representative: the proof uses the existing actual Fourier reconstruction
and the distribution-preserving H1 inclusion. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory TemperedDistribution
open scoped Topology ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261020.NativeRellich
open NativeFourierRegularity
open KnotHolonomy.Dots.Development.SingularAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem nativeBesselInclusion_zero_value (u : H^{1}(V,ℂ)) :
    (nativeBesselInclusion 1 0 (by norm_num) u).toLp =
      EuclideanDerivatives.value u := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := (volume : Measure V)) (p := 2))
  change ((nativeBesselInclusion 1 0 (by norm_num) u).toLp : 𝓢'(V,ℂ)) =
    (EuclideanDerivatives.value u : 𝓢'(V,ℂ))
  have h := (nativeBesselInclusion 1 0 (by norm_num) u).bessel_toDistr_eq_toLp
  simp only [besselPotential_zero,ContinuousLinearMap.id_apply,
    nativeBesselInclusion_toDistr] at h
  exact h.symm.trans (EuclideanDerivatives.value_toDistribution u).symm

theorem nativeBesselLocalizedInclusion_eq_value (K : Set V) (hK : IsCompact K) :
    nativeBesselLocalizedInclusion K hK =
      nativeLpSubsetRestriction K hK.measurableSet ∘L
        (EuclideanDerivatives.value (E := V) (F := ℂ)).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (nativeLpSubsetRestriction K hK.measurableSet)
    (nativeBesselInclusion_zero_value u)

def nativeWeakGraphLocalizedValue (K : Set EuclideanGraphEquivalence.Base)
    (hK : IsCompact K) :
    EuclideanWeakGraph.AmbientWeakH1 →L[ℝ]
      Lp ℂ 2 (nativeCompactSubsetVolume K) :=
  nativeLpSubsetRestriction K hK.measurableSet ∘L
    (EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections).restrictScalars ℝ

theorem nativeWeakGraphLocalizedValue_eq (K : Set EuclideanGraphEquivalence.Base)
    (hK : IsCompact K) :
    nativeWeakGraphLocalizedValue K hK =
      nativeBesselLocalizedInclusion K hK ∘L
        EuclideanGraphEquivalence.fromWeak.restrictScalars ℝ := by
  rw [nativeBesselLocalizedInclusion_eq_value]
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (nativeLpSubsetRestriction K hK.measurableSet)
    (EuclideanGraphEquivalence.value_fromWeak u).symm

theorem nativeWeakGraphLocalizedValue_isCompact
    (K : Set EuclideanGraphEquivalence.Base) (hK : IsCompact K) :
    IsCompactOperator (nativeWeakGraphLocalizedValue K hK) := by
  rw [nativeWeakGraphLocalizedValue_eq K hK]
  exact (nativeBesselLocalizedInclusion_isCompact K hK).comp_clm
    (EuclideanGraphEquivalence.fromWeak.restrictScalars ℝ)

theorem nativeWeakGraphLocalizedValue_ae
    (K : Set EuclideanGraphEquivalence.Base) (hK : IsCompact K)
    (u : EuclideanWeakGraph.AmbientWeakH1) :
    (nativeWeakGraphLocalizedValue K hK u : K → ℂ) =ᵐ[nativeCompactSubsetVolume K]
      (fun x => EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections u x.val) :=
  nativeLpSubsetRestriction_ae K hK.measurableSet _

end KnotHolonomy.ContractRevision20261020.NativeRellich
