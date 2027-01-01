import Incoming747FiniteSaturation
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

theorem incoming747_localized_average (n : ℕ) (hn : 0<n) (a : incomingCapBall)
    (U : Set incomingCapBall) (hU : IsOpen U) (ha : incomingNativeBallMap n a∈U) :
    ∃ (F : incomingCapBall → ℝ) (Q : Set incomingCapBall),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧ (∀ q,F (incomingMetricDeck n 1 q)=F q) ∧
      F a=0 ∧ IsCompact Q ∧ Q⊆(incomingNativeBallMap n) ⁻¹' U ∧ (∀ q∉Q,F q=1) := by
  classical
  letI : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  obtain ⟨f,sf,fa,C,hC,cU,out⟩ := incoming747_localized_cutoff n hn a U hU ha
  let F := incoming738Average n f
  have sF : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F := incoming738Average_smooth n f sf
  let Q := ⋃ j : Fin n, (incomingMetricDeck n (j.val:ℤ)) ⁻¹' C
  have hQ : IsCompact Q := isCompact_iUnion (fun j=>
    (incomingMetricDeck n (j.val:ℤ)).toHomeomorph.isCompact_preimage.mpr hC)
  have oF : ∀ q∉Q,F q=1 := by
    intro q hq
    apply incoming738Average_one n hn f q
    intro j hj
    apply out
    intro h
    apply hq
    apply mem_iUnion.mpr
    refine ⟨⟨j,hj⟩,?_⟩
    change incomingMetricDeck n (j:ℤ) q ∈ C
    rwa [← incomingMetricDeck_iterate n j]
  have subQ : Q ⊆ (incomingNativeBallMap n) ⁻¹' U := incoming747_finite_saturation_subset n hn C U cU
  exact ⟨F,Q,sF,incoming738Average_invariant n hn f,incoming738Average_zero n f a fa,hQ,subQ,oF⟩

#print axioms incoming747_localized_average
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
