import GG02OriginalProjectionQuotient
import GG02OriginalFullProjectionFibers
import Incoming715LocalEscape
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

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod

theorem outgoing756_localized_cutoff (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (a : CapFilledCarrier x d n)
    (U : Set (ClosedBall4))
    (hU : IsOpen U) (ha : capBranchedProjection x d n a∈U) :
    letI := capFilledChartedSpace x d n hn
    ∃ F : CapFilledCarrier x d n → ℝ, ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ j<n,F ((capFilledPositiveDeck x d n)^[j] a)=0) ∧
      ∃ C : Set (CapFilledCarrier x d n), IsCompact C ∧ C⊆(capBranchedProjection x d n) ⁻¹' U ∧
        ∀ q∉C,F q=1 := by
  classical
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let D := capFilledPositiveDeck x d n
  let A := range (fun j : Fin n => D^[j.val] a)
  have ac : IsCompact A := (Set.finite_range _).isCompact
  have sub : A ⊆ (capBranchedProjection x d n) ⁻¹' U := by
    rintro _ ⟨j,rfl⟩
    change capBranchedProjection x d n (D^[j.val] a)∈U
    rw [originalFullCapProjection_iterate]
    exact ha
  obtain ⟨C,hC,aC,cU⟩ := exists_compact_between ac
    (hU.preimage (capBranchedProjection_continuous x d n)) sub
  obtain ⟨f,zero,one,_⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 4) (n:=(⊤:ℕ∞))
    (s:=A) (t:=(interior C)ᶜ) ac.isClosed isOpen_interior.isClosed_compl
    (Set.disjoint_left.mpr (fun q hqa hqnot => hqnot (aC hqa)))
  refine ⟨f,f.contMDiff,?_,C,hC,cU,?_⟩
  · intro j hj
    exact zero ⟨⟨j,hj⟩,rfl⟩
  · intro q hq
    exact one (fun hi => hq (interior_subset hi))
#print axioms outgoing756_localized_cutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
