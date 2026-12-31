import ActualMirrorSignedDisk12.NeatCosts
import KnotHolonomy.Family.DoubleTwistUpperDisk

/-! Actual family consumers. The intended Tran positive/negative convention is
the fixed mirror of the current native actualKnot; no original equality is assumed. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace ActualMirrorSignedDisk12Receiver
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Topology.SignedConwayTwoBox NormalizedIntegerTangle
open ClaspNumber NeighborhoodNeatClaspNumber IntrinsicNeatClaspNumber
open ActualTranEqualBoxAmbient12 ActualMirrorSignedDisk12

/-- Exact signed partition of the existing chosen actual upper disk. -/
theorem actualUpperDisk_signed_partition (m : ℕ) :
    positiveDoublePointCount (DoubleTwistUpperDisk.upperDisk m)+
      negativeDoublePointCount (DoubleTwistUpperDisk.upperDisk m)=m :=
  (disk_total_eq_positive_add_negative _).symm.trans (DoubleTwistUpperDisk.upperDisk_totalDoublePointCount m)

/-- Actual reflected upper boundary is precisely the intended literal convention. -/
theorem mirroredUpperRepresentative_intended (m : ℕ) (hm : 2≤m) :
    mk (mirrorRepresentative (DoubleTwistUpperDisk.upperRepresentative m))=
      signedConwayKnot .tran m m .positive .negative :=
  (mirrorKnot_mk _).symm.trans
    ((congrArg mirrorKnot (DoubleTwistUpperDisk.upperRepresentative_knot_eq m)).trans
      (mirror_actualKnot_eq_intended m hm))

/-- Literal reflected map, exact total, and exact sign count supplied by a real
existing disk. This does not assign an unproved sign to its crossing events. -/
theorem intended_actual_upper_disk (m : ℕ) (hm : 2≤m) :
    ∃ K : Representative, mk K=signedConwayKnot .tran m m .positive .negative ∧
      ∃ D : ImmersedDisk K,
        D.map=reflection ∘ (DoubleTwistUpperDisk.upperDisk m).map ∧
        totalDoublePointCount D=m ∧
        positiveDoublePointCount D=negativeDoublePointCount (DoubleTwistUpperDisk.upperDisk m) ∧
        negativeDoublePointCount D=positiveDoublePointCount (DoubleTwistUpperDisk.upperDisk m) := by
  refine ⟨_,mirroredUpperRepresentative_intended m hm,reflectedDisk (DoubleTwistUpperDisk.upperDisk m),
    reflectedDisk_map _,?_,reflectedDisk_positive _,reflectedDisk_negative _⟩
  rw [reflectedDisk_total,DoubleTwistUpperDisk.upperDisk_totalDoublePointCount]

/-- The exact remaining sign calculation for the mirrored chosen upper disk. -/
theorem reflectedActualUpper_positive_eq_complement (m : ℕ) :
    positiveDoublePointCount (reflectedDisk (DoubleTwistUpperDisk.upperDisk m))=
      m-positiveDoublePointCount (DoubleTwistUpperDisk.upperDisk m) := by
  rw [reflectedDisk_positive]
  have h := actualUpperDisk_signed_partition m
  omega

theorem intended_totalCost_eq_actual (m : ℕ) (hm : 2≤m) :
    collaredClaspCost (signedConwayKnot .tran m m .positive .negative)=
      collaredClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [← mirror_actualKnot_eq_intended m hm,totalCost_mirror]

theorem intended_totalCost_le (m : ℕ) (hm : 2≤m) :
    collaredClaspCost (signedConwayKnot .tran m m .positive .negative)≤(m : ℕ∞) := by
  rw [intended_totalCost_eq_actual m hm]
  exact DoubleTwistUpperDisk.collaredClaspCost_le m

/-- The intended positive cost is the current original's auxiliary negative cost. -/
theorem intended_positiveCost_eq_actual_negative (m : ℕ) (hm : 2≤m) :
    collaredPositiveClaspCost (signedConwayKnot .tran m m .positive .negative)=
      collaredNegativeClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [← mirror_actualKnot_eq_intended m hm,positiveCost_mirror]

theorem intended_negativeCost_eq_actual_positive (m : ℕ) (hm : 2≤m) :
    collaredNegativeClaspCost (signedConwayKnot .tran m m .positive .negative)=
      collaredPositiveClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [← mirror_actualKnot_eq_intended m hm,negativeCost_mirror]

theorem intended_positiveCost_le (m : ℕ) (hm : 2≤m) :
    collaredPositiveClaspCost (signedConwayKnot .tran m m .positive .negative)≤(m : ℕ∞) :=
  (collaredPositiveClaspCost_le_collaredClaspCost _).trans (intended_totalCost_le m hm)

/-- Precisely the actual all-representative negative lower-bound input required
for any intended positive lower bound, including the requested ceiling bound. -/
theorem intended_positive_lower_iff (m : ℕ) (hm : 2≤m) (n : ℕ∞) :
    n≤collaredPositiveClaspCost (signedConwayKnot .tran m m .positive .negative) ↔
      ∀ K : Representative, mk K=OrientedDoubleTwistEmbedding.actualKnot m →
        ∀ D : ImmersedDisk K, n≤(negativeDoublePointCount D : ℕ∞) := by
  rw [intended_positiveCost_eq_actual_negative m hm,le_negativeCost_iff]

theorem intended_intrinsic_positiveCost_eq_actual_negative (m : ℕ) (hm : 2≤m) :
    intrinsicNeatPositiveClaspCost (signedConwayKnot .tran m m .positive .negative)=
      intrinsicNeatNegativeClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [← mirror_actualKnot_eq_intended m hm,intrinsicPositiveCost_mirror]

theorem intended_neighborhood_positiveCost_eq_actual_negative (m : ℕ) (hm : 2≤m) :
    neighborhoodNeatPositiveClaspCost (signedConwayKnot .tran m m .positive .negative)=
      neighborhoodNeatNegativeClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) := by
  rw [← mirror_actualKnot_eq_intended m hm,neighborhoodPositiveCost_mirror]

/-- A genuine zero-positive disk would force positive cost zero in its actual
class. No such zero-positive disk is assumed to exist here. -/
theorem positiveCost_zero_of_actual_disk {k : Knot} (K : Representative) (hK : mk K=k)
    (D : ImmersedDisk K) (hzero : positiveDoublePointCount D=0) :
    collaredPositiveClaspCost k=0 := by
  apply le_antisymm _ zero_le
  simpa only [hzero,Nat.cast_zero] using positiveCost_le_of_disk K hK D

/-- Likewise a real zero-negative disk would give zero-positive cost of the
mirror, showing why an unsigned upper disk alone cannot settle a signed bound. -/
theorem positiveMirrorCost_zero_of_actual_negative_disk {k : Knot} (K : Representative) (hK : mk K=k)
    (D : ImmersedDisk K) (hzero : negativeDoublePointCount D=0) :
    collaredPositiveClaspCost (mirrorKnot k)=0 := by
  rw [positiveCost_mirror]
  apply le_antisymm _ zero_le
  simpa only [hzero,Nat.cast_zero] using negativeCost_le_of_disk K hK D

end ActualMirrorSignedDisk12Receiver