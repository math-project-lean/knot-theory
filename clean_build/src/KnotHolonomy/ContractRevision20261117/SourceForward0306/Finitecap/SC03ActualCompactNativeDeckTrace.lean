import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03SupportedAtlasDeckTransfer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualDeckWeightedTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "C" => sc02Chart x d n hn
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn
local notation "Fsup" => actualTopFormSupport x d n hn
local notation "coeff" => signedTopCoefficient x d n hn

/-- Invariance of literal global SC02 Tplus under the original positive
deck pullback, including forms supported across the axis. -/
theorem actualTplus_positiveDeck (a : Top) :
    (actualSC02 x d n hn).Tplus (actualPositiveCompactPullback x d n hn a) =
      (actualSC02 x d n hn).Tplus a := by
  let b : Top := actualPositiveCompactPullback x d n hn a
  have hNZ (u : Top) (p : M) (z : E4) (h : coeff u.val p z ≠ 0) : (C p).symm z ∈ Fsup u.val := by
    by_contra hnz
    exact h (signedTopCoefficient_zero x d n hn u.val p z hnz)
  have hK : IsCompact (σ ⁻¹' Fsup a.val) := homeomorph_preimage_compact x d n hn a.property σ
  have hCl : IsClosed (σ ⁻¹' Fsup a.val) := isClosed_closure.preimage (Homeomorph.continuous σ)
  exact supportedAtlasTrace_moved C (fun u : Top => coeff u.val) (fun u : Top => Fsup u.val)
    (actualSC02 x d n hn) σ a b (actualPositiveCompactPullback_support x d n hn a)
    (exists_nativeTracePartition x d n hn _ hK hCl) hNZ
    (weightedSignedTop_integrable x d n hn)
    (actualPositiveWeightedTrace x d n hn a)

#print axioms actualTplus_positiveDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
