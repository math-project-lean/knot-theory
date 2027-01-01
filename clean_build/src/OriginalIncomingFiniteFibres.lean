import OriginalIncomingAllFibres
import FiniteDeckOrbitDistance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
open SourceActualIncomingMetricDeck001
theorem actualIncomingDeck_intRepresentative (n:ℕ) (hn:0<n) (k:ℤ) :
    ∃ j:Fin n,∀ a:incomingCapBall,(incomingMetricDeck n 1)^[j.val] a=incomingMetricDeck n k a := by
  let N : ℤ := n
  let z:=k%N
  have hp : 0<N := by dsimp only [N];exact_mod_cast hn
  have hz : 0≤z := Int.emod_nonneg _ hp.ne'
  have hlt : z < N := Int.emod_lt_of_pos _ hp
  let j : Fin n := ⟨z.toNat,(Int.toNat_lt hz).2 hlt⟩
  refine ⟨j,?_⟩
  intro a
  have per : Function.Periodic (fun i:ℤ=>incomingMetricDeck n i a) N := by
    intro i
    have add := congrFun (incomingMetricDeck_add n i N) a
    have ord : incomingMetricDeck n N a=a := congrFun (incomingMetricDeck_order n hn) a
    simpa only [Function.comp_apply,ord,id_eq] using add
  have dec : z+(k/N)*N=k := by dsimp [z]; rw [Int.emod_def];ring
  have v := per.int_mul (k/N) z
  change incomingMetricDeck n (z+(k/N)*N) a=incomingMetricDeck n z a at v
  rw [dec] at v
  rw [incomingMetricDeck_iterate]
  change incomingMetricDeck n (z.toNat:ℤ) a=incomingMetricDeck n k a
  rw [Int.toNat_of_nonneg hz];exact v.symm
theorem actualIncomingBallProjection_fibre_fin (n:ℕ) (hn:0<n) (a b:incomingCapBall) :
    incomingNativeBallMap n b=incomingNativeBallMap n a ↔
    ∃ j:Fin n,b=(incomingMetricDeck n 1)^[j.val] a := by
  rw [actualIncomingBallProjection_fibre_int n hn]
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨j,eq⟩:=actualIncomingDeck_intRepresentative n hn k
    exact ⟨j,(eq a).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j.val,congrFun (incomingMetricDeck_iterate n j.val) a⟩
#print axioms actualIncomingBallProjection_fibre_fin
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
