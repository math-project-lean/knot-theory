import RellichCompactTransport
import KnotHolonomy.ContractRevision20261020.NativeBesselLocalizedRellich

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
open KnotHolonomy.ContractRevision20261020.NativeRellich

namespace P038.RellichFiniteSynthesis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

abbrev Spectrum := Lp ℂ 2 (volume : Measure V)
abbrev LocalValues (K : Set V) := Lp ℂ 2 (nativeCompactSubsetVolume K)

/-- The finite collection of exact compact Fourier synthesis maps. -/
def finiteSynthesis (K : Set V) (hK : IsCompact K) :
    (ι → Spectrum (V := V)) →L[ℝ] (ι → LocalValues K) :=
  ContinuousLinearMap.pi fun j =>
    (nativeLocalizedBesselSynthesis K hK).comp (ContinuousLinearMap.proj j)

@[simp] theorem finiteSynthesis_apply (K : Set V) (hK : IsCompact K)
    (z : ι → Spectrum (V := V)) (j : ι) :
    finiteSynthesis K hK z j = nativeLocalizedBesselSynthesis K hK (z j) := rfl

theorem finiteSynthesis_isCompact (K : Set V) (hK : IsCompact K) :
    IsCompactOperator (finiteSynthesis (ι := ι) K hK) := by
  apply RellichCompactTransport.compact_pi
  intro j
  exact (nativeLocalizedBesselSynthesis_isCompact K hK).comp_clm
    (ContinuousLinearMap.proj j : (ι → Spectrum (V := V)) →L[ℝ] Spectrum (V := V))

/-- The original Bessel value restriction, one map for every genuine finite
coordinate derivative. -/
def finiteBesselRestriction (K : Set V) (hK : IsCompact K) :
    (ι → BesselPotentialSpace V ℂ 1 2) →L[ℝ] (ι → LocalValues K) :=
  ContinuousLinearMap.pi fun j =>
    (nativeBesselLocalizedInclusion K hK).comp (ContinuousLinearMap.proj j)

def finiteBesselFourierCoordinates :
    (ι → BesselPotentialSpace V ℂ 1 2) →L[ℝ] (ι → Spectrum (V := V)) :=
  ContinuousLinearMap.pi fun j =>
    nativeBesselFourierCoordinates.comp (ContinuousLinearMap.proj j)

/-- The compact Fourier construction evaluates to precisely the original
localized Bessel values, rather than a replacement operator. -/
theorem finiteSynthesis_original_coordinates (K : Set V) (hK : IsCompact K) :
    (finiteSynthesis (ι := ι) K hK).comp finiteBesselFourierCoordinates =
      finiteBesselRestriction K hK := by
  apply ContinuousLinearMap.ext
  intro u
  funext j
  change nativeLocalizedBesselSynthesis K hK (nativeBesselFourierCoordinates (u j)) =
    nativeBesselLocalizedInclusion K hK (u j)
  rw [nativeBesselLocalizedInclusion_eq]
  rfl

theorem finiteBesselRestriction_isCompact (K : Set V) (hK : IsCompact K) :
    IsCompactOperator (finiteBesselRestriction (ι := ι) K hK) := by
  rw [← finiteSynthesis_original_coordinates]
  exact (finiteSynthesis_isCompact K hK).comp_clm finiteBesselFourierCoordinates

/-- The same finite spectral witness is used for each original coordinate. -/
theorem finiteSynthesis_original_values (K : Set V) (hK : IsCompact K)
    (u : ι → BesselPotentialSpace V ℂ 1 2) (j : ι) :
    finiteSynthesis K hK (finiteBesselFourierCoordinates u) j =
      nativeBesselLocalizedInclusion K hK (u j) := by
  have h := congrArg (fun T => T u j) (finiteSynthesis_original_coordinates (ι := ι) K hK)
  exact h

#print axioms finiteSynthesis_isCompact
#print axioms finiteSynthesis_original_coordinates
#print axioms finiteBesselRestriction_isCompact

end P038.RellichFiniteSynthesis
