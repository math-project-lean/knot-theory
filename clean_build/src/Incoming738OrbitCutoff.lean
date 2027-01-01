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

theorem incoming738_orbit_cutoff (n : ℕ) (hn : 0<n) (a b : incomingCapBall)
    (different : incomingNativeBallMap n a ≠ incomingNativeBallMap n b) :
    ∃ F : incomingCapBall → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ j<n,F ((incomingMetricDeck n 1)^[j] a)=0) ∧
      (∀ j<n,F ((incomingMetricDeck n 1)^[j] b)=1) ∧
      ∃ C : Set incomingCapBall, IsCompact C ∧ ∀ q∉C,F q=1 := by
  classical
  letI : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  let D := incomingMetricDeck n 1
  let A := range (fun j : Fin n => D^[j.val] a)
  let B := range (fun j : Fin n => D^[j.val] b)
  have ac : IsCompact A := (Set.finite_range _).isCompact
  have bc : IsClosed B := (Set.finite_range _).isClosed
  have proj (j : ℕ) (q : incomingCapBall) : incomingNativeBallMap n (D^[j] q)=incomingNativeBallMap n q := by
    rw [show (D : incomingCapBall → incomingCapBall)^[j]=incomingMetricDeck n (j:ℤ) from incomingMetricDeck_iterate n j]
    exact incomingMetricDeck_cover n hn (j:ℤ) q
  have sub : A ⊆ Bᶜ := by
    rintro _ ⟨j,rfl⟩ ⟨k,hk⟩
    apply different
    calc
      incomingNativeBallMap n a = incomingNativeBallMap n (D^[j.val] a) := (proj _ _).symm
      _ = incomingNativeBallMap n (D^[k.val] b) := congrArg _ hk.symm
      _ = incomingNativeBallMap n b := proj _ _
  obtain ⟨C,hC,aC,cB⟩ := exists_compact_between ac bc.isOpen_compl sub
  obtain ⟨f,zero,one,_⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n:=(⊤ : ℕ∞))
    (s:=A) (t:=(interior C)ᶜ) ac.isClosed isOpen_interior.isClosed_compl
    (Set.disjoint_left.mpr (fun q hqa hqnot => hqnot (aC hqa)))
  refine ⟨f,f.contMDiff,?_,?_,C,hC,?_⟩
  · intro j hj
    exact zero ⟨⟨j,hj⟩,rfl⟩
  · intro j hj
    apply one
    intro hmem
    exact cB (interior_subset hmem) ⟨⟨j,hj⟩,rfl⟩
  · intro q hq
    exact one (fun hi => hq (interior_subset hi))
#print axioms incoming738_orbit_cutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
