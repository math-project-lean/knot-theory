import ActualMirrorSignedDisk12.Intrinsic
import ActualMirrorSignedDisk12.ClaspCosts

/-! Negative costs and their exact actual conversions. All infima range over
ALL representatives; the auxiliary negative infima are not classical identifications. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace ActualMirrorSignedDisk12
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open ClaspNumber NeighborhoodImmersedDisk IntrinsicImmersedDisk
open NeighborhoodNeatClaspNumber IntrinsicNeatClaspNumber NeatDiskCollarStraightening
open ActualTranEqualBoxAmbient12

/-- Auxiliary all-representative neighborhood-neat negative infimum. -/
def neighborhoodNeatNegativeClaspCost (k : Knot) : ℕ∞ :=
  neatLeastCount (fun d : NeatDiskWitness k => neatNegativeDoublePointCount d.disk)

/-- Auxiliary all-representative native-neat negative infimum. -/
def intrinsicNeatNegativeClaspCost (k : Knot) : ℕ∞ :=
  intrinsicLeastCount (fun d : IntrinsicNeatDiskWitness k => intrinsicNeatNegativeDoublePointCount d.disk)

theorem neighborhoodNegativeCost_eq_collared (k : Knot) :
    neighborhoodNeatNegativeClaspCost k=collaredNegativeClaspCost k := by
  apply le_antisymm
  · apply (le_leastCount_iff _ _).mpr
    intro d
    have h := neatLeastCount_le
      (fun w : NeatDiskWitness k => neatNegativeDoublePointCount w.disk) (NeatDiskWitness.ofCollared d)
    exact h
  · apply (le_neatLeastCount_iff _ _).mpr
    intro d
    simpa only [straighten_negative_count] using
      (negativeCost_le_of_disk d.representative d.knot_eq (straighten d.disk))

theorem intrinsicNegativeCost_eq_neighborhood (k : Knot) :
    intrinsicNeatNegativeClaspCost k=neighborhoodNeatNegativeClaspCost k := by
  apply le_antisymm
  · apply (le_neatLeastCount_iff _ _).mpr
    intro d
    have h := intrinsicLeastCount_le
      (fun w : IntrinsicNeatDiskWitness k => intrinsicNeatNegativeDoublePointCount w.disk)
      (IntrinsicNeatDiskWitness.ofNeighborhood d)
    simpa only [intrinsicNeatNegativeClaspCost,show (IntrinsicNeatDiskWitness.ofNeighborhood d).disk=
      IntrinsicNeatImmersedDisk.ofNeighborhood d.disk from rfl,ofNeighborhood_negative_count] using h
  · apply (le_intrinsicLeastCount_iff _ _).mpr
    intro d
    have h := neatLeastCount_le
      (fun w : NeatDiskWitness k => neatNegativeDoublePointCount w.disk) d.toNeighborhood
    simpa only [neighborhoodNeatNegativeClaspCost,show d.toNeighborhood.disk=d.disk.toNeighborhood from rfl,toNeighborhood_negative_count] using h

theorem intrinsicNegativeCost_eq_collared (k : Knot) :
    intrinsicNeatNegativeClaspCost k=collaredNegativeClaspCost k :=
  (intrinsicNegativeCost_eq_neighborhood k).trans (neighborhoodNegativeCost_eq_collared k)

theorem neighborhoodPositiveCost_mirror (k : Knot) :
    neighborhoodNeatPositiveClaspCost (mirrorKnot k)=neighborhoodNeatNegativeClaspCost k := by
  rw [neighborhoodNeatPositiveClaspCost_eq_collared,positiveCost_mirror,neighborhoodNegativeCost_eq_collared]

theorem neighborhoodNegativeCost_mirror (k : Knot) :
    neighborhoodNeatNegativeClaspCost (mirrorKnot k)=neighborhoodNeatPositiveClaspCost k := by
  rw [neighborhoodNegativeCost_eq_collared,negativeCost_mirror,neighborhoodNeatPositiveClaspCost_eq_collared]

theorem neighborhoodTotalCost_mirror (k : Knot) :
    neighborhoodNeatClaspCost (mirrorKnot k)=neighborhoodNeatClaspCost k := by
  rw [neighborhoodNeatClaspCost_eq_collared,neighborhoodNeatClaspCost_eq_collared,totalCost_mirror]

theorem intrinsicPositiveCost_mirror (k : Knot) :
    intrinsicNeatPositiveClaspCost (mirrorKnot k)=intrinsicNeatNegativeClaspCost k := by
  rw [intrinsicNeatPositiveClaspCost_eq_collared,positiveCost_mirror,intrinsicNegativeCost_eq_collared]

theorem intrinsicNegativeCost_mirror (k : Knot) :
    intrinsicNeatNegativeClaspCost (mirrorKnot k)=intrinsicNeatPositiveClaspCost k := by
  rw [intrinsicNegativeCost_eq_collared,negativeCost_mirror,intrinsicNeatPositiveClaspCost_eq_collared]

theorem intrinsicTotalCost_mirror (k : Knot) :
    intrinsicNeatClaspCost (mirrorKnot k)=intrinsicNeatClaspCost k := by
  rw [intrinsicNeatClaspCost_eq_collared,intrinsicNeatClaspCost_eq_collared,totalCost_mirror]

/-- Actual neighborhood-neat witnesses transport with the fixed quotient mirror. -/
def reflectedNeatWitness {k : Knot} (d : NeatDiskWitness k) : NeatDiskWitness (mirrorKnot k) where
  representative := mirrorRepresentative d.representative
  knot_eq := (mirrorKnot_mk d.representative).symm.trans (congrArg mirrorKnot d.knot_eq)
  disk := reflectedNeighborhoodNeat d.disk

/-- Actual intrinsic-neat witnesses transport with the fixed quotient mirror. -/
def reflectedIntrinsicNeatWitness {k : Knot} (d : IntrinsicNeatDiskWitness k) :
    IntrinsicNeatDiskWitness (mirrorKnot k) where
  representative := mirrorRepresentative d.representative
  knot_eq := (mirrorKnot_mk d.representative).symm.trans (congrArg mirrorKnot d.knot_eq)
  disk := reflectedIntrinsicNeat d.disk

theorem reflectedNeatWitness_counts {k : Knot} (d : NeatDiskWitness k) :
    neatPositiveDoublePointCount (reflectedNeatWitness d).disk=neatNegativeDoublePointCount d.disk ∧
    neatNegativeDoublePointCount (reflectedNeatWitness d).disk=neatPositiveDoublePointCount d.disk ∧
    neatTotalDoublePointCount (reflectedNeatWitness d).disk=neatTotalDoublePointCount d.disk :=
  ⟨reflectedNeighborhoodNeat_positive d.disk,reflectedNeighborhoodNeat_negative d.disk,
    reflectedNeighborhoodNeat_total d.disk⟩

theorem reflectedIntrinsicNeatWitness_counts {k : Knot} (d : IntrinsicNeatDiskWitness k) :
    intrinsicNeatPositiveDoublePointCount (reflectedIntrinsicNeatWitness d).disk=intrinsicNeatNegativeDoublePointCount d.disk ∧
    intrinsicNeatNegativeDoublePointCount (reflectedIntrinsicNeatWitness d).disk=intrinsicNeatPositiveDoublePointCount d.disk ∧
    intrinsicNeatTotalDoublePointCount (reflectedIntrinsicNeatWitness d).disk=intrinsicNeatTotalDoublePointCount d.disk :=
  ⟨reflectedIntrinsicNeat_positive d.disk,reflectedIntrinsicNeat_negative d.disk,
    reflectedIntrinsicNeat_total d.disk⟩

/-- Collar straightening and literal reflection have exactly matching actual
image sets, even though the existing extension/collar choices need not match off-disk. -/
theorem straighten_reflection_images {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    doubleImages (straighten (reflectedNeighborhoodNeat D)).map=reflection '' doubleImages (straighten D).map ∧
    positiveDoubleImages (straighten (reflectedNeighborhoodNeat D)).map=reflection '' negativeDoubleImages (straighten D).map ∧
    negativeDoubleImages (straighten (reflectedNeighborhoodNeat D)).map=reflection '' positiveDoubleImages (straighten D).map := by
  refine ⟨?_,?_,?_⟩
  · rw [straighten_doubleImages,straighten_doubleImages,reflectedNeighborhoodNeat_map]
    exact OrthogonalDiskTransport.doubleImages_transport reflection D.map
  · rw [straighten_positiveDoubleImages,straighten_negativeImages]
    exact reflectedNeighborhood_positiveImages D.toNeighborhoodProperImmersedDisk
  · rw [straighten_negativeImages,straighten_positiveDoubleImages]
    exact reflectedNeighborhood_negativeImages D.toNeighborhoodProperImmersedDisk

end ActualMirrorSignedDisk12