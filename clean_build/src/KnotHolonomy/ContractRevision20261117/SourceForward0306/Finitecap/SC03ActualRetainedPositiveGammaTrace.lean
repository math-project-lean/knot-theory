import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualCompactNativeDeckTrace
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03OriginalGammaOn030
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ScalarPullbackInversePair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open ActualCapInteriorCyclicHcComplexRepresentation074 ActualCapLowerCoefficientEmbedding028 ActualCapProductGammaRawPullback075 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn
local notation "τ" => Homeomorph.symm σ
local notation "Fsup" => actualTopFormSupport x d n hn
local notation "g₊" => Multiplicative.ofAdd (1 : ZMod n)

def actualPositiveGammaCompact (a : Top) : Top := by
  refine ⟨nativeScalarPullback x d n hn τ (retainedPositiveDeck_inverse_smooth x d n hn) 4 a.val,?_⟩
  apply (homeomorph_preimage_compact x d n hn a.property τ).of_isClosed_subset isClosed_closure
  exact nativeScalarPullback_support x d n hn τ (retainedPositiveDeck_inverse_smooth x d n hn) 4 a.val

theorem nativeScalarPullback_congr {f g : M ≃ₜ M} (h : f = g)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f)
    (hg : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ g)
    (k : ℕ) (a : Forms k) :
    nativeScalarPullback x d n hn f hf k a = nativeScalarPullback x d n hn g hg k a := by
  subst g
  rfl

theorem actualPositiveGammaCompact_raw (a : Top) :
    (actualPositiveGammaCompact x d n hn a).val =
      actualNativeGamma x d n hn g₊ 4 a.val := by
  unfold actualNativeGamma
  have h : capInteriorCyclicHomeomorphRepresentation x d n hn g₊⁻¹ = τ := by
    rw [map_inv,capInteriorCyclicHomeomorphRepresentation_positive]
    rfl
  exact (nativeScalarPullback_congr x d n hn h
    (actualNativeGammaMap_smooth x d n hn g₊) (retainedPositiveDeck_inverse_smooth x d n hn) 4 a.val).symm

theorem actualPositiveGammaCompact_is_retained (a : Top) (p : M) :
    capProductGammaRawPullback x d n hn 4 g₊ (capLowerRawEmbedding x d n hn 4 a.val.val) p =
      capLowerRawEmbedding x d n hn 4 (actualPositiveGammaCompact x d n hn a).val.val p := by
  rw [actualPositiveGammaCompact_raw]
  exact actualNativeGamma_is_retained_028 x d n hn g₊ 4 a.val p

theorem actualPositiveGammaCompact_trace (a : Top) :
    (actualSC02 x d n hn).Tplus (actualPositiveGammaCompact x d n hn a) =
      (actualSC02 x d n hn).Tplus a := by
  let b := actualPositiveGammaCompact x d n hn a
  have he : actualPositiveCompactPullback x d n hn b = a := by
    apply Subtype.ext
    exact nativeScalarPullback_inverse_pair x d n hn σ (retainedPositiveDeck_smooth x d n hn)
      (retainedPositiveDeck_inverse_smooth x d n hn) 4 a.val
  have h := actualTplus_positiveDeck x d n hn b
  rw [he] at h
  exact h.symm

#print axioms actualPositiveGammaCompact_is_retained
#print axioms actualPositiveGammaCompact_trace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
