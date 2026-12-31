import KnotHolonomy.Geometry.ClaspNumber
import KnotHolonomy.Geometry.CollaredIsotopyAttachment
import KnotHolonomy.Geometry.CrossingHomotopyTransport
import KnotHolonomy.Unknotting.DiagramEquivalence.ImageReparametrization
import KnotHolonomy.Unknotting.DiagramEquivalence.GeometricFiniteness

/-!
# Actual collared disk construction along geometric crossing paths

An actual disk is moved by the ambient isotopy witnessing equality of its
boundary knot class with a crossing representative. Equality of the resulting
embedded images then supplies an actual circle diffeomorphism. Precomposing the
crossing movie by that diffeomorphism aligns the boundary exactly, so the actual
crossing attachment applies without extending a circle map over a disk.

Starting with the explicit standard unknot disk, this gives a disk with exactly
one actual double image per crossing. The minimum actual geometric crossing path
therefore bounds the collared clasp cost. Identification of this collared disk
model with a separately defined classical clasp number remains a separate claim.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Geometry.ClaspUpperBound
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry
open ClaspNumber

/-- The explicit linear standard disk gives an actual zero-count witness. -/
def standardDiskWitness : DiskWitness unknot :=
  ⟨unknotRepresentative, rfl, Family.StandardUnknotDisk.standardUnknotDisk⟩

@[simp] theorem standardDiskWitness_totalDoublePointCount :
    totalDoublePointCount standardDiskWitness.disk = 0 :=
  Family.StandardUnknotDisk.standardUnknotDisk_totalDoublePointCount

/-- Align actual representatives by an actual isotopy and an actual source
reparametrization, then attach the actual crossing trace. -/
theorem exists_diskWitness_after_crossing {k l : Knot}
    (d : DiskWitness k) (h : Crossing k l) :
    ∃ d' : DiskWitness l,
      totalDoublePointCount d'.disk = totalDoublePointCount d.disk + 1 := by
  obtain ⟨K, L, hK, hL, hCross⟩ := h
  have hClass : mk d.representative = mk K := d.knot_eq.trans hK.symm
  obtain ⟨Φ, hΦ⟩ := (mk_eq_mk_iff d.representative K).mp hClass
  let M : Representative := d.representative.transDiffeomorph Φ.final
  let movedDisk : ImmersedDisk M := CollaredIsotopyAttachment.isotopyDisk d.disk Φ
  have hRange : Set.range M = Set.range K := by
    dsimp only [M]
    rw [TauCeti.SmoothEmbedding.range_transDiffeomorph]
    exact hΦ
  let e := ImageReparametrization.sourceDiffeomorphOfRangeEq K M hRange.symm
  have hSource : K.compDiffeomorph e = M :=
    ImageReparametrization.compDiffeomorph_sourceDiffeomorphOfRangeEq K M hRange.symm
  have hAligned := CrossingHomotopyTransport.representativeCrossing_precomp hCross e
  rw [hSource] at hAligned
  obtain ⟨targetDisk, hCount⟩ :=
    CrossingHomotopyTransport.exists_disk_after_representativeCrossing movedDisk hAligned
  refine ⟨⟨L.compDiffeomorph e, (mk_compDiffeomorph L e).trans hL, targetDisk⟩, ?_⟩
  change totalDoublePointCount targetDisk = totalDoublePointCount d.disk + 1
  exact hCount.trans (congrArg (fun n : ℕ => n + 1)
    (CollaredIsotopyAttachment.isotopyDisk_totalDoublePointCount d.disk Φ))

/-- Every actual exact crossing path constructs an actual disk with the exact
path length added to the starting disk's actual total double-image count. -/
theorem exists_diskWitness_after_exactPath {n : ℕ} {k l : Knot}
    (p : ExactPath Crossing n k l) (d : DiskWitness k) :
    ∃ d' : DiskWitness l,
      totalDoublePointCount d'.disk = totalDoublePointCount d.disk + n := by
  induction p with
  | refl => exact ⟨d, by simp⟩
  | tail p h ih =>
      obtain ⟨middleDisk, hMiddle⟩ := ih d
      obtain ⟨targetDisk, hTarget⟩ := exists_diskWitness_after_crossing middleDisk h
      refine ⟨targetDisk, ?_⟩
      rw [hTarget, hMiddle, Nat.add_assoc]

/-- Every actual path from the unknot gives an actual disk with exactly its
number of crossings as total double-image count. -/
theorem exists_diskWitness_of_exactPath_from_unknot {n : ℕ} {k : Knot}
    (p : ExactPath Crossing n unknot k) :
    ∃ d : DiskWitness k, totalDoublePointCount d.disk = n := by
  simpa only [standardDiskWitness_totalDoublePointCount, zero_add] using
    exists_diskWitness_after_exactPath p standardDiskWitness

/-- The same exact-count construction applies to a path to the unknot by
actual crossing reversal. -/
theorem exists_diskWitness_of_exactPath_to_unknot {n : ℕ} {k : Knot}
    (p : ExactPath Crossing n k unknot) :
    ∃ d : DiskWitness k, totalDoublePointCount d.disk = n :=
  exists_diskWitness_of_exactPath_from_unknot (p.reverse (fun h => h.symm))

/-- The attained minimum actual geometric crossing path supplies an actual
disk with total count exactly the natural geometric unknotting number. -/
theorem exists_diskWitness_count_eq_geometricUnknottingNumber (k : Knot) :
    ∃ d : DiskWitness k,
      totalDoublePointCount d.disk = geometricUnknottingNumber k :=
  exists_diskWitness_of_exactPath_to_unknot (geometricUnknottingNumber_minimal k).1

/-- The collared total clasp cost is bounded by the actual natural geometric
unknotting number, cast to the extended naturals. -/
theorem collaredClaspCost_le_geometricUnknottingNumber (k : Knot) :
    collaredClaspCost k ≤ (geometricUnknottingNumber k : ℕ∞) := by
  obtain ⟨d, hd⟩ := exists_diskWitness_count_eq_geometricUnknottingNumber k
  simpa only [hd] using totalCost_le_of_disk d.representative d.knot_eq d.disk

/-- The actual extended geometric crossing cost bounds the actual collared
clasp cost. -/
theorem collaredClaspCost_le_unknottingCost (k : Knot) :
    collaredClaspCost k ≤ unknottingCost k := by
  simpa only [geometricUnknottingNumber_cast] using
    collaredClaspCost_le_geometricUnknottingNumber k

/-- The actual unsigned upper bound also bounds the positive collared cost. -/
theorem collaredPositiveClaspCost_le_unknottingCost (k : Knot) :
    collaredPositiveClaspCost k ≤ unknottingCost k :=
  (collaredPositiveClaspCost_le_collaredClaspCost k).trans
    (collaredClaspCost_le_unknottingCost k)

/-- Actual disk existence follows from the proved minimum geometric path. -/
theorem nonempty_diskWitness (k : Knot) : Nonempty (DiskWitness k) := by
  obtain ⟨d, _⟩ := exists_diskWitness_count_eq_geometricUnknottingNumber k
  exact ⟨d⟩

/-- The collared clasp cost is finite because an actual disk has been built. -/
theorem collaredClaspCost_ne_top (k : Knot) : collaredClaspCost k ≠ ⊤ :=
  ne_top_of_le_ne_top (geometric_unknottingCost_ne_top k)
    (collaredClaspCost_le_unknottingCost k)

/-- The positive collared clasp cost is finite for the same actual reason. -/
theorem collaredPositiveClaspCost_ne_top (k : Knot) : collaredPositiveClaspCost k ≠ ⊤ :=
  ne_top_of_le_ne_top (geometric_unknottingCost_ne_top k)
    (collaredPositiveClaspCost_le_unknottingCost k)

end KnotHolonomy.Geometry.ClaspUpperBound
