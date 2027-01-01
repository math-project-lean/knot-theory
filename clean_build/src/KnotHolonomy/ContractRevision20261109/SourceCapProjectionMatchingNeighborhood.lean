import KnotHolonomy.ContractRevision20261109.SourceActualCapInvariantMetric

/-! Shrink a genuine full-cover matching neighbourhood to an actual
neighbourhood downstairs whose ENTIRE projection preimage stays matched.
The compact filled carrier supplies closedness of the projected bad set.
No new collar-matching hypothesis is added to the original Input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapProjectionMatchingNeighborhood
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledHausdorff SourceCapFilledCompact SourceCapMetricBoundaryCoverage

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capBranchedProjection_surjective : Surjective (capBranchedProjection x d n) := by
  intro y
  by_cases hy : y.val∈sourceCapDivisor x d
  · obtain ⟨p,hp⟩ := hy
    refine ⟨capBranchInclusion x d n p,?_⟩
    apply Subtype.ext
    exact (capBranchedProjection_axis x d n p).trans hp
  · obtain ⟨e,he⟩ := capCyclicCoverProjection_surjective x d n (⟨y,hy⟩ : SourceCapComplement x d)
    refine ⟨capCoverInclusion x d n e,?_⟩
    exact congrArg Subtype.val he

def capDownstairsMatchingSet (W : Set (CapFilledCarrier x d n)) : Set ClosedBall4 :=
  (capBranchedProjection x d n '' Wᶜ)ᶜ

include hn in
theorem capDownstairsMatchingSet_isOpen
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) :
    IsOpen (capDownstairsMatchingSet x d n W) := by
  letI := capFilled_compactSpace x d n hn
  have hK : IsCompact ((W : Set (CapFilledCarrier x d n))ᶜ) := W.isOpen.isClosed_compl.isCompact
  exact (hK.image (capBranchedProjection_continuous x d n)).isClosed.isOpen_compl

theorem capDownstairsMatchingSet_preimage
    (W : Set (CapFilledCarrier x d n)) :
    capBranchedProjection x d n ⁻¹' capDownstairsMatchingSet x d n W⊆W := by
  intro z hz
  by_contra hnot
  exact hz ⟨z,hnot,rfl⟩

theorem capDownstairsMatchingSet_boundary
    (W : Set (CapFilledCarrier x d n)) (hW : capProjectedBoundary x d n⊆W)
    (y : ClosedBall4) (hy : ‖y.val‖=1) : y∈capDownstairsMatchingSet x d n W := by
  rintro ⟨z,hz,hzy⟩
  apply hz
  apply hW
  change ‖(capBranchedProjection x d n z).val‖=1
  rw [hzy]
  exact hy

include hn in
theorem capDownstairsMatchingSet_exists
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : capProjectedBoundary x d n⊆W) :
    ∃ V : TopologicalSpace.Opens ClosedBall4,
      (∀ y : ClosedBall4,‖y.val‖=1→y∈V) ∧
      capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4)⊆W := by
  exact ⟨⟨capDownstairsMatchingSet x d n W,
    capDownstairsMatchingSet_isOpen x d n hn W⟩,
    capDownstairsMatchingSet_boundary x d n W hW,
    capDownstairsMatchingSet_preimage x d n W⟩

#print axioms capBranchedProjection_surjective
#print axioms capDownstairsMatchingSet_exists
end KnotHolonomy.ContractRevision20261109.SourceCapProjectionMatchingNeighborhood
