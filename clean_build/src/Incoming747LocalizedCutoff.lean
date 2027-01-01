import Incoming738CyclicAverage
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

theorem incoming747_localized_cutoff (n : ℕ) (hn : 0<n) (a : incomingCapBall)
    (U : Set incomingCapBall) (hU : IsOpen U) (ha : incomingNativeBallMap n a∈U) :
    ∃ F : incomingCapBall → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ j<n,F ((incomingMetricDeck n 1)^[j] a)=0) ∧
      ∃ C : Set incomingCapBall, IsCompact C ∧ C⊆(incomingNativeBallMap n) ⁻¹' U ∧
        ∀ q∉C,F q=1 := by
  classical
  letI : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  let D := incomingMetricDeck n 1
  let A := range (fun j : Fin n => D^[j.val] a)
  have ac : IsCompact A := (Set.finite_range _).isCompact
  have sub : A ⊆ (incomingNativeBallMap n) ⁻¹' U := by
    rintro _ ⟨j,rfl⟩
    change incomingNativeBallMap n (D^[j.val] a)∈U
    rw [show (D : incomingCapBall → incomingCapBall)^[j.val]=incomingMetricDeck n (j.val:ℤ) from incomingMetricDeck_iterate n j.val,
      incomingMetricDeck_cover n hn (j.val:ℤ) a]
    exact ha
  obtain ⟨C,hC,aC,cU⟩ := exists_compact_between ac (hU.preimage (incomingNativeBallMap n).continuous) sub
  obtain ⟨f,zero,one,_⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n:=(⊤:ℕ∞))
    (s:=A) (t:=(interior C)ᶜ) ac.isClosed isOpen_interior.isClosed_compl
    (Set.disjoint_left.mpr (fun q hqa hqnot => hqnot (aC hqa)))
  refine ⟨f,f.contMDiff,?_,C,hC,cU,?_⟩
  · intro j hj
    exact zero ⟨⟨j,hj⟩,rfl⟩
  · intro q hq
    exact one (fun hi => hq (interior_subset hi))
#print axioms incoming747_localized_cutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
