import KnotHolonomy.ContractRevision20261111.SourceMetricPullbackNaturality002
import KnotHolonomy.ContractRevision20261111.SourceTensorPullbackPointwise004
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDeckRestriction002

/-!
The actual full-ball incoming metric restricted to its UPSTAIRS ordinary
complement. Both commuting squares use the literal original C_n and the
literal positive deck action. This tensor is not the downstairs metric.
The next module transports it through actual inverse derivatives.

Actual full-ball incoming metric restricted to its original upstairs complement. Abstract naturality and actual deck differentials are separately kernel-qualified; no new mathematical hypotheses are introduced.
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

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricRestriction001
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
open KnotHolonomy.ContractRevision20261111.SourceTensorPullbackPointwise004
open SourceActualIncomingMetricDeckRestriction002
export SourceActualIncomingMetricDeckRestriction002
  (incomingOrdinaryMetricDeck incomingOrdinaryMetricDeck_inclusion
   incomingOrdinaryMetricDeck_smooth incomingOrdinaryMetricDeck_cover
   incomingOrdinaryMetricDeck_cover_derivative_apply incomingOrdinaryMetricDeck_inclusion_derivative_apply)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

def incomingUpstairsTensor (p : incomingComplementOpen) :
    TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ :=
  smoothTensorPullback (𝓡 4) (𝓡 4) (Subtype.val : incomingComplementOpen → incomingCapBall)
    (incomingGlobalTensor x d S hnu) p

theorem incomingUpstairsTensor_symmetric (p : incomingComplementOpen)
    (u v : TangentSpace (𝓡 4) p) :
    incomingUpstairsTensor x d S hnu p u v = incomingUpstairsTensor x d S hnu p v u :=
  incomingGlobalTensor_symmetric x d S hnu _ _ _

theorem incomingUpstairsTensor_positive (p : incomingComplementOpen)
    (u : TangentSpace (𝓡 4) p) (hu : u ≠ 0) :
    0 < incomingUpstairsTensor x d S hnu p u u := by
  apply incomingGlobalTensor_positive x d S hnu p.val
  intro hz
  exact hu ((open_inclusion_derivative_bijective (𝓡 4) incomingComplementOpen p).1
    (hz.trans (map_zero _).symm))

include hS in
theorem incomingUpstairsTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingComplementOpen =>
        incomingUpstairsTensor x d S hnu z.proj z.2 z.2) :=
  smoothTensorPullback_quadratic_smooth (𝓡 4) (𝓡 4)
    (Subtype.val : incomingComplementOpen → incomingCapBall) contMDiff_subtype_val
    (incomingGlobalTensor x d S hnu) (incomingGlobalTensor_quadratic_smooth x d S hS hnu)

theorem incomingUpstairsTensor_deck (k : ℤ) (p : incomingComplementOpen)
    (u v : TangentSpace (𝓡 4) p) :
    incomingUpstairsTensor x d S hnu (incomingOrdinaryMetricDeck nu k p)
      (mfderiv (𝓡 4) (𝓡 4) (incomingOrdinaryMetricDeck nu k) p u)
      (mfderiv (𝓡 4) (𝓡 4) (incomingOrdinaryMetricDeck nu k) p v) =
      incomingUpstairsTensor x d S hnu p u v := by
  exact tensorPullback_commuting_deck_apply (M := incomingComplementOpen) (N := incomingCapBall) (𝓡 4) (𝓡 4)
    (Subtype.val : incomingComplementOpen → incomingCapBall)
    (incomingOrdinaryMetricDeck nu k) (incomingMetricDeck nu k)
    (incomingGlobalTensor x d S hnu) p
    (congrFun (incomingOrdinaryMetricDeck_inclusion nu k) p)
    (incomingOrdinaryMetricDeck_inclusion_derivative_apply nu k p)
    (incomingGlobalTensor_deck_metric x d S hnu k p.val) u v

#print axioms incomingOrdinaryMetricDeck_cover_derivative_apply
#print axioms incomingUpstairsTensor_quadratic_smooth
#print axioms incomingUpstairsTensor_deck
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricRestriction001
