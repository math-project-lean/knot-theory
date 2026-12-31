import KnotHolonomy.Family.DoubleTwistBaselineUnknot
import KnotHolonomy.Geometry.OrthogonalKnotTransport
import KnotHolonomy.Geometry.ClaspUpperBound

/-!
# Actual oriented double-twist upper disks

The proved exact geometric crossing path constructs an actual collared immersed
disk witness of the oriented family knot class. Its boundary representative is
retained explicitly: equality of its knot class does not assert literal equality
with the canonical parametrized representative. The selected disk has exactly
`m` actual total double images and at most `m` positive images.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Family.DoubleTwistUpperDisk
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry
open KnotHolonomy.Geometry.ClaspNumber

/-- The actual m-event path transfers through the actual oriented sphere transport. -/
theorem geometric_path_to_unknot (m : ℕ) :
    ExactPath Crossing m (OrientedDoubleTwistEmbedding.actualKnot m) unknot :=
  OrthogonalKnotTransport.oriented_actualKnot_unknottingPath m m
    (DoubleTwistBaselineUnknot.geometric_path_to_unknot m)

/-- Genuine actual disk existence with exactly the proved number of crossing events. -/
theorem exists_upperWitness (m : ℕ) :
    ∃ d : DiskWitness (OrientedDoubleTwistEmbedding.actualKnot m),
      totalDoublePointCount d.disk = m :=
  ClaspUpperBound.exists_diskWitness_of_exactPath_to_unknot (geometric_path_to_unknot m)

/-- A chosen actual witness from proved existence, with its actual boundary presentation. -/
def upperWitness (m : ℕ) : DiskWitness (OrientedDoubleTwistEmbedding.actualKnot m) :=
  Classical.choose (exists_upperWitness m)

@[simp] theorem upperWitness_totalDoublePointCount (m : ℕ) :
    totalDoublePointCount (upperWitness m).disk = m := Classical.choose_spec (exists_upperWitness m)

/-- The actual boundary representative retained by the constructed witness. -/
def upperRepresentative (m : ℕ) : Representative := (upperWitness m).representative

/-- Its class is precisely the common oriented actual family knot. -/
theorem upperRepresentative_knot_eq (m : ℕ) :
    mk (upperRepresentative m) = OrientedDoubleTwistEmbedding.actualKnot m :=
  (upperWitness m).knot_eq

/-- The actual upper disk spans its explicitly retained representative. -/
def upperDisk (m : ℕ) : ImmersedDisk (upperRepresentative m) := (upperWitness m).disk

/-- This is the literal boundary identity; it names the actual chosen representative. -/
theorem upperDisk_boundary_eq (m : ℕ) (z : Circle) :
    (upperDisk m).map (circlePoint z) = ambientKnot (upperRepresentative m) z :=
  (upperDisk m).boundary_eq z

@[simp] theorem upperDisk_totalDoublePointCount (m : ℕ) :
    totalDoublePointCount (upperDisk m) = m := upperWitness_totalDoublePointCount m

theorem upperDisk_totalDoublePointCount_le (m : ℕ) :
    totalDoublePointCount (upperDisk m) ≤ m := (upperDisk_totalDoublePointCount m).le

/-- Counting the actual positive subset gives the required signed upper-disk input. -/
theorem upperDisk_positiveDoublePointCount_le (m : ℕ) :
    positiveDoublePointCount (upperDisk m) ≤ m := by
  simpa only [upperDisk_totalDoublePointCount] using positiveDoublePointCount_le_total (upperDisk m)

theorem upperDisk_count_bounds (m : ℕ) :
    positiveDoublePointCount (upperDisk m) ≤ totalDoublePointCount (upperDisk m) ∧
      totalDoublePointCount (upperDisk m) = m :=
  ⟨positiveDoublePointCount_le_total (upperDisk m), upperDisk_totalDoublePointCount m⟩

/-- The chosen presentation is genuinely ambient-equivalent to the canonical one.
No extension of its source-circle reparametrization over a disk is asserted. -/
theorem upperRepresentative_ambientEquiv (m : ℕ) :
    AmbientEquiv (upperRepresentative m) (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  (mk_eq_mk_iff _ _).mp (upperRepresentative_knot_eq m)

/-- The actual natural geometric unknotting number is bounded by the explicit path length. -/
theorem geometricUnknottingNumber_le (m : ℕ) :
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m :=
  (geometricUnknottingNumber_minimal _).2 m (geometric_path_to_unknot m)

/-- The same actual path bounds the extended geometric crossing cost. -/
theorem unknottingCost_le (m : ℕ) :
    unknottingCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (m : ℕ∞) :=
  unknottingCost_le_of_exactPath (geometric_path_to_unknot m)

/-- The proved invariant chain uses infima over every actual representative and disk. -/
theorem collared_cost_chain (m : ℕ) :
    collaredPositiveClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤
      collaredClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    collaredClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤
      unknottingCost (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    unknottingCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (m : ℕ∞) :=
  ⟨collaredPositiveClaspCost_le_collaredClaspCost _,
    ClaspUpperBound.collaredClaspCost_le_unknottingCost _, unknottingCost_le m⟩

/-- This direct bound is supplied by the actual chosen disk and its exact class certificate. -/
theorem collaredClaspCost_le (m : ℕ) :
    collaredClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (m : ℕ∞) := by
  simpa only [upperDisk_totalDoublePointCount] using
    totalCost_le_of_disk (upperRepresentative m) (upperRepresentative_knot_eq m) (upperDisk m)

theorem collaredPositiveClaspCost_le (m : ℕ) :
    collaredPositiveClaspCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (m : ℕ∞) :=
  (collaredPositiveClaspCost_le_collaredClaspCost _).trans (collaredClaspCost_le m)

/-- Exact actual data consumed by a receiver ranging over arbitrary class representatives. -/
theorem actual_upper_disk (m : ℕ) :
    ∃ K : Representative, mk K = OrientedDoubleTwistEmbedding.actualKnot m ∧
      ∃ D : ImmersedDisk K, totalDoublePointCount D = m ∧ positiveDoublePointCount D ≤ m :=
  ⟨upperRepresentative m, upperRepresentative_knot_eq m, upperDisk m,
    upperDisk_totalDoublePointCount m, upperDisk_positiveDoublePointCount_le m⟩

end KnotHolonomy.Family.DoubleTwistUpperDisk
