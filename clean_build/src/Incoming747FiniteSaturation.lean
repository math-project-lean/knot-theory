import Incoming747LocalizedCutoff
import Finite747Saturation
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001
universe u

theorem incoming747_finite_saturation_subset (n : ℕ) (hn : 0<n)
    (C U : Set incomingCapBall) (cU : C⊆(incomingNativeBallMap n) ⁻¹' U) :
    (⋃ j : Fin n,(incomingMetricDeck n (j.val:ℤ)) ⁻¹' C) ⊆ (incomingNativeBallMap n) ⁻¹' U := by
  exact finite747_saturation_subset (incomingNativeBallMap n)
    (fun j : Fin n => incomingMetricDeck n (j.val:ℤ)) C U
    (fun j q => incomingMetricDeck_cover n hn (j.val:ℤ) q) cU

#print axioms incoming747_finite_saturation_subset
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
