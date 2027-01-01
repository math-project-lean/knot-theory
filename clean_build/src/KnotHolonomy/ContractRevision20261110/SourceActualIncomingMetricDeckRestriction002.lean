import KnotHolonomy.ContractRevision20261111.SourceMetricPullbackNaturality002
import KnotHolonomy.ContractRevision20261111.SourceMetricPullbackPointwise003
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingGlobalMetric001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingOrdinaryCover001

/-!
The actual full-ball incoming metric restricted to its UPSTAIRS ordinary
complement. Both commuting squares use the literal original C_n and the
literal positive deck action. This tensor is not the downstairs metric.
The next module transports it through actual inverse derivatives.

Actual ordinary deck differential identities, split from the unqualified original restriction module to avoid repeated kernel expansion. No new hypotheses.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDeckRestriction002
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceNormalDeckAlgebra
open KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingOrdinaryCover001

open KnotHolonomy.ContractRevision20261111.SourceMetricPullbackNaturality002
open KnotHolonomy.ContractRevision20261111.SourceMetricPullbackPointwise003
def incomingOrdinaryMetricDeck (n : ℕ) (k : ℤ) :
    incomingComplementOpen → incomingComplementOpen :=
  actualIncomingNativeCapRotation (deckCircle n k)

theorem incomingOrdinaryMetricDeck_inclusion (n : ℕ) (k : ℤ) :
    (Subtype.val : incomingComplementOpen → incomingCapBall) ∘ incomingOrdinaryMetricDeck n k =
      (incomingMetricDeck n k : incomingCapBall → incomingCapBall) ∘ Subtype.val := by
  funext p
  apply Subtype.ext
  change (actualIncomingNativeCapRotation (deckCircle n k) p).val.val =
    (incomingMetricBallRotation (deckCircle n k) p.val).val
  rw [actualIncomingNativeCapRotation_value, incomingMetricBallRotation_value]

theorem incomingOrdinaryMetricDeck_smooth (n : ℕ) (k : ℤ) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingOrdinaryMetricDeck n k) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingComplementOpen _).mp
  rw [incomingOrdinaryMetricDeck_inclusion]
  exact (incomingMetricDeck n k).contMDiff.comp contMDiff_subtype_val

theorem incomingOrdinaryMetricDeck_cover (n : ℕ) (hn : 0 < n) (k : ℤ) :
    (actualIncomingNativeCapProjection n : incomingComplementOpen → incomingComplementOpen) ∘
      incomingOrdinaryMetricDeck n k = actualIncomingNativeCapProjection n :=
  funext (actualIncomingNativeCapRotation_projection n hn k)

/- The exact cover differential identity on every model tangent vector.
Writing the common model type explicitly avoids expansion of unrelated base points. -/
set_option backward.isDefEq.respectTransparency true in
theorem incomingOrdinaryMetricDeck_cover_derivative_apply (n : ℕ) (hn : 0 < n) (k : ℤ)
    (p : incomingComplementOpen) (v : E4) :
    @Eq E4
      (mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection n)
        (incomingOrdinaryMetricDeck n k p) (mfderiv (𝓡 4) (𝓡 4) (incomingOrdinaryMetricDeck n k) p v))
      (mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection n) p v) := by
  have hF : MDifferentiable (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection n) :=
    (actualIncomingNativeCapProjection_smooth n).mdifferentiable (by simp)
  have hD : MDifferentiable (𝓡 4) (𝓡 4) (incomingOrdinaryMetricDeck n k) :=
    (incomingOrdinaryMetricDeck_smooth n k).mdifferentiable (by simp)
  exact mfderiv_comp_fixed_apply (M := incomingComplementOpen) (N := incomingComplementOpen)
    (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection n : incomingComplementOpen → incomingComplementOpen)
    (incomingOrdinaryMetricDeck n k) p
    (hF (incomingOrdinaryMetricDeck n k p)) (hD p) (incomingOrdinaryMetricDeck_cover n hn k) v

/- The literal inclusion/whole-ball deck square, differentiated on every vector. -/
set_option backward.isDefEq.respectTransparency true in
theorem incomingOrdinaryMetricDeck_inclusion_derivative_apply (n : ℕ) (k : ℤ)
    (p : incomingComplementOpen) (v : E4) :
    @Eq E4
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingComplementOpen → incomingCapBall)
        (incomingOrdinaryMetricDeck n k p) (mfderiv (𝓡 4) (𝓡 4) (incomingOrdinaryMetricDeck n k) p v))
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck n k) p.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingComplementOpen → incomingCapBall) p v)) := by
  have hF : MDifferentiable (𝓡 4) (𝓡 4)
      (Subtype.val : incomingComplementOpen → incomingCapBall) :=
    (contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : incomingComplementOpen → incomingCapBall)).mdifferentiable (by simp)
  have hD : MDifferentiable (𝓡 4) (𝓡 4) (incomingOrdinaryMetricDeck n k) :=
    (incomingOrdinaryMetricDeck_smooth n k).mdifferentiable (by simp)
  have hG : MDifferentiable (𝓡 4) (𝓡 4) (incomingMetricDeck n k) :=
    (incomingMetricDeck n k).contMDiff.mdifferentiable (by simp)
  exact mfderiv_commuting_square_apply (M := incomingComplementOpen) (N := incomingCapBall)
    (𝓡 4) (𝓡 4) (Subtype.val : incomingComplementOpen → incomingCapBall)
    (incomingOrdinaryMetricDeck n k) (incomingMetricDeck n k) p
    (hF (incomingOrdinaryMetricDeck n k p)) (hD p) (hG p.val) (hF p)
    (incomingOrdinaryMetricDeck_inclusion n k) v

#print axioms incomingOrdinaryMetricDeck_cover_derivative_apply
#print axioms incomingOrdinaryMetricDeck_inclusion_derivative_apply
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDeckRestriction002
