import SC22DeckLocalTransport
import SC22DeckAxisExtension
import SC22DeckCoverExtension

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity Filter
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The literal positive deck sends every original ambient-chart admissible
simplex to another original admissible simplex, including axis and boundary. -/
theorem positiveDeck_hasSmoothNeighborhood
    (m : SimplexCategoryᵒᵖ) (s : (SC20Actual.filledSingular x d n).obj m)
    (hs : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) m s) :
    letI := capFilledChartedSpace x d n hn
    SC20Actual.hasSmoothNeighborhood (𝓡∂4) m
      ((positiveSingularMap x d n hn).app m s) := by
  apply positiveDeck_admissible_of_localAmbient x d n hn ?_ m s hs
  letI := capFilledChartedSpace x d n hn
  intro p q hq
  cases p with
  | inl e =>
    have hq' : q ∈ (capFilledCoverChart x d n e).source := by
      rw [extChartAt_source] at hq
      exact hq
    obtain ⟨f,V,G,hV,hqV,hPq,hG,hread⟩ := positiveCover_ambient_extension x d n e q hq'
    refine ⟨capCoverInclusion x d n f,V,G,hV,hqV,?_,hG,?_⟩
    · rw [extChartAt_source]
      exact hPq
    · intro y hy hPy hyV
      exact hread y (by rw [extChartAt_source] at hy; exact hy)
        (by rw [extChartAt_source] at hPy; exact hPy) hyV
  | inr p =>
    have hq' : q ∈ (capFilledAxisChart x d n hn p).source := by
      rw [extChartAt_source] at hq
      exact hq
    refine ⟨capBranchInclusion x d n p,univ,positiveAxisLinear n,isOpen_univ,
      mem_univ _,?_,(positiveAxisLinear n).contDiff.contDiffOn,?_⟩
    · rw [extChartAt_source]
      exact positiveAxis_source x d n hn p q hq'
    · intro y hy hPy hyV
      exact positiveAxis_coordinates x d n hn p y
        (by rw [extChartAt_source] at hy; exact hy)

/-- The canonical simplicial endomorphism of the SAME original smooth subcomplex. -/
def positiveSmoothMap : (SC20Actual.filledSmoothSingular x d n hn : SSet) ⟶
    (SC20Actual.filledSmoothSingular x d n hn : SSet) :=
  SSet.Subcomplex.lift
    ((SC20Actual.filledSmoothSingular x d n hn).ι ≫ positiveSingularMap x d n hn)
    (by
      intro m s hs
      obtain ⟨t,rfl⟩ := hs
      exact positiveDeck_hasSmoothNeighborhood x d n hn m t.val t.property)

@[simp] theorem positiveSmoothMap_apply_val (m : SimplexCategoryᵒᵖ)
    (s : (SC20Actual.filledSmoothSingular x d n hn : SSet).obj m) :
    ((positiveSmoothMap x d n hn).app m s).val =
      (positiveSingularMap x d n hn).app m s.val := rfl

#print axioms positiveDeck_hasSmoothNeighborhood
#print axioms positiveSmoothMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
