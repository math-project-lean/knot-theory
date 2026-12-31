import KnotHolonomy.Geometry.ClaspUpperBound
import KnotHolonomy.Geometry.CollaredSliceDisk
import KnotHolonomy.Family.DoubleTwistUpperDisk

/-!
# Natural clasp numbers in the actual collared disk model

Actual geometric crossing paths construct a collared immersed disk for every
knot, so both extended costs are finite. Their natural values retain the exact
costs and are attained by actual disks over actual representatives. The total
zero condition is the existing collared slice condition. A zero positive value
only asserts an actual disk with no positive double images.

Identification with a separately defined classical clasp number remains open.
-/

noncomputable section
namespace KnotHolonomy.Geometry.NaturalClaspNumber
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.ClaspNumber
open KnotHolonomy.Geometry.CollaredSliceDisk

/-- The finite minimum number of actual positive double images. -/
def collaredPositiveClaspNumber (k : Knot) : ℕ :=
  (collaredPositiveClaspCost k).toNat

/-- The finite minimum number of actual total double images. -/
def collaredClaspNumber (k : Knot) : ℕ := (collaredClaspCost k).toNat

@[simp] theorem collaredPositiveClaspNumber_cast (k : Knot) :
    (collaredPositiveClaspNumber k : ℕ∞) = collaredPositiveClaspCost k :=
  ENat.natCast_toNat (ClaspUpperBound.collaredPositiveClaspCost_ne_top k)

@[simp] theorem collaredClaspNumber_cast (k : Knot) :
    (collaredClaspNumber k : ℕ∞) = collaredClaspCost k :=
  ENat.natCast_toNat (ClaspUpperBound.collaredClaspCost_ne_top k)

/-- The actual natural minimum bounds every actual positive-count witness. -/
theorem collaredPositiveClaspNumber_le_diskWitness {k : Knot} (d : DiskWitness k) :
    collaredPositiveClaspNumber k ≤ positiveDoublePointCount d.disk := by
  apply ENat.natCast_le_natCast.mp
  rw [collaredPositiveClaspNumber_cast]
  exact positiveCost_le_of_disk d.representative d.knot_eq d.disk

theorem collaredClaspNumber_le_diskWitness {k : Knot} (d : DiskWitness k) :
    collaredClaspNumber k ≤ totalDoublePointCount d.disk := by
  apply ENat.natCast_le_natCast.mp
  rw [collaredClaspNumber_cast]
  exact totalCost_le_of_disk d.representative d.knot_eq d.disk

theorem collaredPositiveClaspNumber_le_of_disk {k : Knot} (K : Representative)
    (hK : mk K = k) (D : ImmersedDisk K) :
    collaredPositiveClaspNumber k ≤ positiveDoublePointCount D :=
  collaredPositiveClaspNumber_le_diskWitness ⟨K, hK, D⟩

theorem collaredClaspNumber_le_of_disk {k : Knot} (K : Representative)
    (hK : mk K = k) (D : ImmersedDisk K) :
    collaredClaspNumber k ≤ totalDoublePointCount D :=
  collaredClaspNumber_le_diskWitness ⟨K, hK, D⟩

/-- Well-ordering and the constructed actual disk give an attained natural minimum. -/
theorem exists_positive_minimizer (k : Knot) :
    ∃ d : DiskWitness k,
      positiveDoublePointCount d.disk = collaredPositiveClaspNumber k := by
  obtain ⟨d, hd⟩ := ClaspNumber.exists_minimizer
    (fun d : DiskWitness k => positiveDoublePointCount d.disk)
    (ClaspUpperBound.nonempty_diskWitness k)
  refine ⟨d, ENat.natCast_inj.mp ?_⟩
  rw [collaredPositiveClaspNumber_cast]
  exact hd

theorem exists_total_minimizer (k : Knot) :
    ∃ d : DiskWitness k,
      totalDoublePointCount d.disk = collaredClaspNumber k := by
  obtain ⟨d, hd⟩ := ClaspNumber.exists_minimizer
    (fun d : DiskWitness k => totalDoublePointCount d.disk)
    (ClaspUpperBound.nonempty_diskWitness k)
  refine ⟨d, ENat.natCast_inj.mp ?_⟩
  rw [collaredClaspNumber_cast]
  exact hd

/-- An actual positive minimizing disk, retaining its actual boundary representative. -/
def positiveMinimizer (k : Knot) : DiskWitness k :=
  Classical.choose (exists_positive_minimizer k)

/-- An actual total minimizing disk; it need not be the positive minimizing disk. -/
def totalMinimizer (k : Knot) : DiskWitness k :=
  Classical.choose (exists_total_minimizer k)

@[simp] theorem positiveMinimizer_count (k : Knot) :
    positiveDoublePointCount (positiveMinimizer k).disk = collaredPositiveClaspNumber k :=
  Classical.choose_spec (exists_positive_minimizer k)

@[simp] theorem totalMinimizer_count (k : Knot) :
    totalDoublePointCount (totalMinimizer k).disk = collaredClaspNumber k :=
  Classical.choose_spec (exists_total_minimizer k)

theorem positiveMinimizer_minimal (k : Knot) (d : DiskWitness k) :
    positiveDoublePointCount (positiveMinimizer k).disk ≤ positiveDoublePointCount d.disk := by
  rw [positiveMinimizer_count]
  exact collaredPositiveClaspNumber_le_diskWitness d

theorem totalMinimizer_minimal (k : Knot) (d : DiskWitness k) :
    totalDoublePointCount (totalMinimizer k).disk ≤ totalDoublePointCount d.disk := by
  rw [totalMinimizer_count]
  exact collaredClaspNumber_le_diskWitness d

theorem collaredPositiveClaspNumber_le_collaredClaspNumber (k : Knot) :
    collaredPositiveClaspNumber k ≤ collaredClaspNumber k := by
  apply ENat.natCast_le_natCast.mp
  rw [collaredPositiveClaspNumber_cast, collaredClaspNumber_cast]
  exact collaredPositiveClaspCost_le_collaredClaspCost k

theorem collaredClaspNumber_le_geometricUnknottingNumber (k : Knot) :
    collaredClaspNumber k ≤ geometricUnknottingNumber k := by
  apply ENat.natCast_le_natCast.mp
  rw [collaredClaspNumber_cast]
  exact ClaspUpperBound.collaredClaspCost_le_geometricUnknottingNumber k

/-- Both natural collared minima are bounded by the actual geometric crossing minimum. -/
theorem collared_number_chain (k : Knot) :
    collaredPositiveClaspNumber k ≤ collaredClaspNumber k ∧
      collaredClaspNumber k ≤ geometricUnknottingNumber k :=
  ⟨collaredPositiveClaspNumber_le_collaredClaspNumber k,
    collaredClaspNumber_le_geometricUnknottingNumber k⟩

/-- Zero total count is exactly injectivity of an actual disk in this collared model. -/
theorem collaredClaspNumber_eq_zero_iff_collaredSlice (k : Knot) :
    collaredClaspNumber k = 0 ↔ CollaredSlice k := by
  have hzero : collaredClaspNumber k = 0 ↔ collaredClaspCost k = 0 := by
    constructor
    · intro h
      rw [← collaredClaspNumber_cast, h, Nat.cast_zero]
    · intro h
      apply ENat.natCast_inj.mp
      rw [collaredClaspNumber_cast, h, Nat.cast_zero]
  exact hzero.trans (totalCost_eq_zero_iff_collaredSlice k)

/-- Zero positive count asserts a disk without positive images, not zero total count. -/
theorem collaredPositiveClaspNumber_eq_zero_iff_exists_zero_positive_disk (k : Knot) :
    collaredPositiveClaspNumber k = 0 ↔
      ∃ K : Representative, mk K = k ∧
        ∃ D : ImmersedDisk K, positiveDoublePointCount D = 0 := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_positive_minimizer k
    exact ⟨d.representative, d.knot_eq, d.disk, hd.trans h⟩
  · rintro ⟨K, hK, D, hD⟩
    apply Nat.eq_zero_of_le_zero
    simpa only [hD] using collaredPositiveClaspNumber_le_of_disk K hK D

@[simp] theorem collaredPositiveClaspNumber_unknot :
    collaredPositiveClaspNumber unknot = 0 := by
  simp only [collaredPositiveClaspNumber, positiveCost_unknot, ENat.toNat_zero]

@[simp] theorem collaredClaspNumber_unknot : collaredClaspNumber unknot = 0 := by
  simp only [collaredClaspNumber, totalCost_unknot, ENat.toNat_zero]

/-- The actual oriented family path bounds the total natural collared clasp number. -/
theorem oriented_family_collaredClaspNumber_le (m : ℕ) :
    collaredClaspNumber (Family.OrientedDoubleTwistEmbedding.actualKnot m) ≤ m :=
  (collaredClaspNumber_le_geometricUnknottingNumber _).trans
    (Family.DoubleTwistUpperDisk.geometricUnknottingNumber_le m)

theorem oriented_family_collaredPositiveClaspNumber_le (m : ℕ) :
    collaredPositiveClaspNumber (Family.OrientedDoubleTwistEmbedding.actualKnot m) ≤ m :=
  (collaredPositiveClaspNumber_le_collaredClaspNumber _).trans
    (oriented_family_collaredClaspNumber_le m)

end KnotHolonomy.Geometry.NaturalClaspNumber