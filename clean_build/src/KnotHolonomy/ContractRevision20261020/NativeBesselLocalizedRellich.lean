import KnotHolonomy.ContractRevision20261020.NativeSmoothFourierCompactIdentity
import KnotHolonomy.ContractRevision20261020.NativeLpFourierSynthesisDifference
import KnotHolonomy.ContractRevision20261020.NativeBesselRellichCutoffs

/-! Local Rellich compactness for the actual original Euclidean Bessel
H1-to-L2 inclusion. The localized actual inverse Fourier synthesis is the
operator-norm limit of the SAME literal compact kernel truncations. The
final map retains the original distribution through the genuine H1-to-H0
inclusion and then restricts its actual L2 class to the compact set. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory FourierTransform
open scoped Topology ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261020.NativeRellich
open NativeFourierRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def nativeLocalizedBesselSynthesis (K : Set V) (hK : IsCompact K) :
    Lp ℂ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume K) :=
  nativeLpSubsetRestriction K hK.measurableSet ∘L
    (nativeLpFourierSynthesis (nativeBesselInclusionSymbol 1 0)
      (nativeBesselInclusionSymbol_temperate 1 0) 1
      (nativeBesselInclusionSymbol_norm_le 1 0 (by norm_num))).restrictScalars ℝ

def nativeLocalizedBesselApproximation (K : Set V) (hK : IsCompact K) (n : ℕ) :
    Lp ℂ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume K) :=
  nativeLpSubsetRestriction K hK.measurableSet ∘L
    (nativeLpFourierSynthesis (nativeRellichTruncatedSymbol n)
      (nativeRellichTruncatedSymbol_temperate n) 1
      (nativeRellichTruncatedSymbol_norm_le n)).restrictScalars ℝ

theorem nativeLocalizedBesselApproximation_isCompact (K : Set V)
    (hK : IsCompact K) (n : ℕ) :
    IsCompactOperator (nativeLocalizedBesselApproximation K hK n) :=
  nativeLocalizedSmoothFourierSynthesis_isCompact K
    (Metric.closedBall 0 (nativeRellichRadius n + 1)) hK (isCompact_closedBall _ _)
    (nativeRellichTruncatedSymbol n) (nativeRellichTruncatedSymbol_temperate n) 1
    (nativeRellichTruncatedSymbol_norm_le n) (nativeRellichTruncatedSymbol_support n)

theorem nativeLocalizedBesselApproximation_error (K : Set V)
    (hK : IsCompact K) (n : ℕ) :
    ‖nativeLocalizedBesselApproximation K hK n - nativeLocalizedBesselSynthesis K hK‖ ≤
      nativeRellichTailBound n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (nativeRellichTailBound_nonneg n)
  intro u
  change ‖nativeLpSubsetRestriction K hK.measurableSet
      (nativeLpFourierSynthesis (nativeRellichTruncatedSymbol n)
        (nativeRellichTruncatedSymbol_temperate n) 1
        (nativeRellichTruncatedSymbol_norm_le n) u) -
    nativeLpSubsetRestriction K hK.measurableSet
      (nativeLpFourierSynthesis (nativeBesselInclusionSymbol 1 0)
        (nativeBesselInclusionSymbol_temperate 1 0) 1
        (nativeBesselInclusionSymbol_norm_le 1 0 (by norm_num)) u)‖ ≤ _
  rw [← map_sub]
  refine (nativeLpSubsetRestriction_norm_le K hK.measurableSet _).trans ?_
  rw [norm_sub_rev]
  exact nativeLpFourierSynthesis_difference_norm_le
    (nativeBesselInclusionSymbol 1 0) (nativeRellichTruncatedSymbol n)
    (nativeBesselInclusionSymbol_temperate 1 0) (nativeRellichTruncatedSymbol_temperate n)
    1 1 (nativeRellichTailBound n) (nativeRellichTailBound_nonneg n)
    (nativeBesselInclusionSymbol_norm_le 1 0 (by norm_num))
    (nativeRellichTruncatedSymbol_norm_le n) (nativeRellichTruncatedSymbol_error_bound n) u

theorem nativeLocalizedBesselSynthesis_isCompact (K : Set V) (hK : IsCompact K) :
    IsCompactOperator (nativeLocalizedBesselSynthesis K hK) := by
  have hlim : Tendsto (nativeLocalizedBesselApproximation K hK) atTop
      (𝓝 (nativeLocalizedBesselSynthesis K hK)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _)
      (nativeLocalizedBesselApproximation_error K hK) nativeRellichTailBound_tendsto_zero
  exact isCompactOperator_of_tendsto hlim
    (Eventually.of_forall (nativeLocalizedBesselApproximation_isCompact K hK))

def nativeBesselLocalizedInclusion (K : Set V) (hK : IsCompact K) :
    H^{1}(V,ℂ) →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume K) :=
  nativeLpSubsetRestriction K hK.measurableSet ∘L
    (((BesselPotentialSpace.toLpₗᵢ V ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
      nativeBesselInclusion 1 0 (by norm_num)).restrictScalars ℝ

def nativeBesselFourierCoordinates : H^{1}(V,ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure V) :=
  (((Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (BesselPotentialSpace.toLpₗᵢ V ℂ 1 2).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

theorem nativeBesselLocalizedInclusion_eq (K : Set V) (hK : IsCompact K) :
    nativeBesselLocalizedInclusion K hK =
      nativeLocalizedBesselSynthesis K hK ∘L nativeBesselFourierCoordinates := by
  apply ContinuousLinearMap.ext
  intro u
  rfl

theorem nativeBesselLocalizedInclusion_isCompact (K : Set V) (hK : IsCompact K) :
    IsCompactOperator (nativeBesselLocalizedInclusion K hK) := by
  rw [nativeBesselLocalizedInclusion_eq K hK]
  exact (nativeLocalizedBesselSynthesis_isCompact K hK).comp_clm nativeBesselFourierCoordinates

theorem nativeBesselLocalizedInclusion_ae (K : Set V) (hK : IsCompact K)
    (u : H^{1}(V,ℂ)) :
    (nativeBesselLocalizedInclusion K hK u : K → ℂ) =ᵐ[nativeCompactSubsetVolume K]
      (fun x => (nativeBesselInclusion 1 0 (by norm_num) u).toLp x.val) :=
  nativeLpSubsetRestriction_ae K hK.measurableSet _

end KnotHolonomy.ContractRevision20261020.NativeRellich
