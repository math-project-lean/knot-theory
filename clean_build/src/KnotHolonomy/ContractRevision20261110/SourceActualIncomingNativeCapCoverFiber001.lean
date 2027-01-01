import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapGauge001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeckIsotropy001
import KnotHolonomy.ContractRevision20261109.SourceNormalTensorDescent

/-! The geometric fibre part of the actual incoming cap descent caller.
This is split from attempt741 without changing its declarations or SOURCE
assumptions. The original declaration namespace is retained for callers.
All proof credit is pending the new same-source build and exact-owner audit.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Bundle
open scoped Topology

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapDescent001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261109.SourceNormalCoverDeckFiber
open SourceActualTwoCapComplement SourceActualIncomingBallNative001
open SourceNativeComplexCover SourceActualIncomingNativeCapGauge001
open SourceActualIncomingNativeDeckIsotropy001

/-- The original radius-preserving complex cover, with its actual integer
deck fibre; no holomorphic power map replaces the retained radius. -/
theorem actualIncomingNativeComplexCover_fiber (n : ℕ) (hn : 0 < n)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ)
    (h : nativeComplexCover n w = nativeComplexCover n z) :
    ∃ k : ℤ, w = (deckCircle n k : ℂ) * z := by
  have hz' : Complex.orthonormalBasisOneI.repr z ≠ 0 := by
    intro he
    apply hz
    apply Complex.orthonormalBasisOneI.repr.injective
    simpa only [map_zero] using he
  have hc : coverMap n (Complex.orthonormalBasisOneI.repr w) =
      coverMap n (Complex.orthonormalBasisOneI.repr z) := by
    apply normalComplexCLM_injective
    exact h
  obtain ⟨c, hc, hw⟩ :=
    (coverMap_fiber_iff n hz' (Complex.orthonormalBasisOneI.repr w)).mp hc
  obtain ⟨k, rfl⟩ := rootOfUnity_eq_original_deckCircle n hn c hc
  refine ⟨k, ?_⟩
  have he := congrArg normalComplexCLM hw
  rw [normalRotation_complex] at he
  change Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr w) =
    (deckCircle n k : ℂ) * Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr z) at he
  simpa only [LinearIsometryEquiv.symm_apply_apply] using he

#print axioms actualIncomingNativeComplexCover_fiber

/-- Equality of literal fixed-ball cover values fixes the plane component
and the true normal radius, leaving exactly an original integer deck. -/
theorem actualIncomingNativeCover_fiber (n : ℕ) (hn : 0 < n)
    {v : E4} (hv : incomingNormalCoordinate v ≠ 0) (w : E4)
    (h : incomingNativeCover n w = incomingNativeCover n v) :
    ∃ k : ℤ, w = incomingNormalRotation (deckCircle n k) v := by
  have hp : incomingPlaneProjection w = incomingPlaneProjection v := by
    simpa only [incomingNativeCover_plane] using congrArg incomingPlaneProjection h
  have hr : nativeComplexCover n (incomingNormalCoordinate w) =
      nativeComplexCover n (incomingNormalCoordinate v) := by
    simpa only [incomingNativeCover_normal] using congrArg incomingNormalCoordinate h
  obtain ⟨k, hk⟩ := actualIncomingNativeComplexCover_fiber n hn hv
    (incomingNormalCoordinate w) hr
  refine ⟨k, ?_⟩
  calc
    w = incomingPlaneProjection w + incomingNormalEmbedding (incomingNormalCoordinate w) :=
      (incomingPlane_normal_split w).symm
    _ = incomingPlaneProjection v + incomingNormalEmbedding
        ((deckCircle n k : ℂ) * incomingNormalCoordinate v) := by rw [hp, hk]
    _ = incomingNormalRotation (deckCircle n k) v := rfl

#print axioms actualIncomingNativeCover_fiber

theorem actualIncomingNativeCapProjection_fiber (n : ℕ) (hn : 0 < n)
    (p q : incomingComplementOpen)
    (h : actualIncomingNativeCapProjection n q = actualIncomingNativeCapProjection n p) :
    ∃ k : ℤ, q = actualIncomingNativeCapRotation (deckCircle n k) p := by
  have hv : incomingNativeCover n q.val.val = incomingNativeCover n p.val.val :=
    congrArg (fun a : incomingComplementOpen => a.val.val) h
  obtain ⟨k, hk⟩ := actualIncomingNativeCover_fiber n hn
    (actualIncomingCapNormal_ne_zero p) q.val.val hv
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hk

theorem actualIncomingNativeCapProjection_eq_iff_deck (n : ℕ) (hn : 0 < n)
    (p q : incomingComplementOpen) :
    actualIncomingNativeCapProjection n q = actualIncomingNativeCapProjection n p ↔
      ∃ k : ℤ, q = actualIncomingNativeCapRotation (deckCircle n k) p := by
  constructor
  · exact actualIncomingNativeCapProjection_fiber n hn p q
  · rintro ⟨k, rfl⟩
    exact actualIncomingNativeCapRotation_projection n hn k p

def actualIncomingNativeCapChosenPreimage (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) : incomingComplementOpen :=
  Classical.choose (actualIncomingNativeCapProjection_surjective n hn q)

theorem actualIncomingNativeCapChosenPreimage_projection (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) :
    actualIncomingNativeCapProjection n (actualIncomingNativeCapChosenPreimage n hn q) = q :=
  Classical.choose_spec (actualIncomingNativeCapProjection_surjective n hn q)

#print axioms actualIncomingNativeCapProjection_eq_iff_deck
#print axioms actualIncomingNativeCapChosenPreimage_projection
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapDescent001
