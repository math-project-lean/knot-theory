import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualSmoothScalarPullback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped ContDiff Manifold Topology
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
local notation "sgn" => sc02ChartSign x d n hn
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn
local notation "T" => nativeDeckTransition x d n hn σ
local notation "Pb" => nativeScalarPullback x d n hn σ (retainedPositiveDeck_smooth x d n hn)
local notation "Fsup" => actualTopFormSupport x d n hn

theorem homeomorph_preimage_compact {S : Set M} (hS : IsCompact S) (f : M ≃ₜ M) :
    IsCompact (f ⁻¹' S) := by
  have h : f ⁻¹' S = f.symm '' S := by
    ext p
    constructor
    · intro hp
      exact ⟨f p,hp,f.symm_apply_apply p⟩
    · rintro ⟨q,hq,rfl⟩
      change f (f.symm q) ∈ S
      rwa [f.apply_symm_apply]
  rw [h]
  exact hS.image f.symm.continuous

def actualPositiveCompactPullback (a : Top) : Top := by
  refine ⟨Pb 4 a.val,?_⟩
  apply (homeomorph_preimage_compact x d n hn a.property σ).of_isClosed_subset isClosed_closure
  exact nativeScalarPullback_support x d n hn σ (retainedPositiveDeck_smooth x d n hn) 4 a.val

theorem actualPositiveCompactPullback_support (a : Top) :
    Fsup (actualPositiveCompactPullback x d n hn a).val ⊆ σ ⁻¹' Fsup a.val :=
  nativeScalarPullback_support x d n hn σ (retainedPositiveDeck_smooth x d n hn) 4 a.val

#print axioms homeomorph_preimage_compact
#print axioms actualPositiveCompactPullback_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
