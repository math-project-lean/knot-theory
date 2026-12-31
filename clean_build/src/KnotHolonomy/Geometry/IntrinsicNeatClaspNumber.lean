import KnotHolonomy.Geometry.IntrinsicImmersedDisk
import KnotHolonomy.Geometry.NeighborhoodNeatClaspNumber

/-!
# Clasp costs over every actual native neat standard disk

Both witness transports retain the literal representative and preserve the actual
image sets and oriented counts. The all-representative infima, finite natural
values and concrete minimizers agree with the frozen neighborhood-neat and collared
costs. This does not classify arbitrary genus-zero surfaces or neatify weak proper disks.
-/
noncomputable section
open Set hiding inclusion
open Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Geometry.IntrinsicNeatClaspNumber
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open StandardDiskManifold IntrinsicImmersedDisk NeighborhoodImmersedDisk
open NeighborhoodNeatClaspNumber ClaspNumber NaturalClaspNumber CollaredSliceDisk
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- Projection to the actual proper-disk count; no second image-set definition. -/
def intrinsicNeatTotalDoublePointCount {K : Representative} (D : IntrinsicNeatImmersedDisk K) : ℕ :=
  intrinsicTotalDoublePointCount D.toIntrinsicProperImmersedDisk

def intrinsicNeatPositiveDoublePointCount {K : Representative} (D : IntrinsicNeatImmersedDisk K) : ℕ :=
  intrinsicPositiveDoublePointCount D.toIntrinsicProperImmersedDisk

@[simp] theorem toNeighborhood_total_count {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    neatTotalDoublePointCount D.toNeighborhood = intrinsicNeatTotalDoublePointCount D :=
  congrArg Set.ncard D.toIntrinsicProperImmersedDisk.toNeighborhood_images.1.symm

@[simp] theorem toNeighborhood_positive_count {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    neatPositiveDoublePointCount D.toNeighborhood = intrinsicNeatPositiveDoublePointCount D :=
  congrArg Set.ncard D.toIntrinsicProperImmersedDisk.toNeighborhood_images.2.symm

@[simp] theorem ofNeighborhood_total_count {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    intrinsicNeatTotalDoublePointCount (IntrinsicNeatImmersedDisk.ofNeighborhood D) = neatTotalDoublePointCount D :=
  congrArg Set.ncard (IntrinsicProperImmersedDisk.ofNeighborhood_images D.toNeighborhoodProperImmersedDisk).1

@[simp] theorem ofNeighborhood_positive_count {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    intrinsicNeatPositiveDoublePointCount (IntrinsicNeatImmersedDisk.ofNeighborhood D) = neatPositiveDoublePointCount D :=
  congrArg Set.ncard (IntrinsicProperImmersedDisk.ofNeighborhood_images D.toNeighborhoodProperImmersedDisk).2

theorem intrinsicNeatPositiveDoublePointCount_le_total {K : Representative} (D : IntrinsicNeatImmersedDisk K) :
    intrinsicNeatPositiveDoublePointCount D ≤ intrinsicNeatTotalDoublePointCount D :=
  intrinsicPositiveDoublePointCount_le_total D.toIntrinsicProperImmersedDisk

/-- Every representative and every literal native neat disk is included. -/
structure IntrinsicNeatDiskWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  disk : IntrinsicNeatImmersedDisk representative

namespace IntrinsicNeatDiskWitness
/-- Keep the representative and choose only its genuinely constructed off-disk extension. -/
def toNeighborhood {k : Knot} (d : IntrinsicNeatDiskWitness k) : NeatDiskWitness k :=
  ⟨d.representative, d.knot_eq, d.disk.toNeighborhood⟩

/-- Literal native restriction of every existing neat witness. -/
def ofNeighborhood {k : Knot} (d : NeatDiskWitness k) : IntrinsicNeatDiskWitness k :=
  ⟨d.representative, d.knot_eq, IntrinsicNeatImmersedDisk.ofNeighborhood d.disk⟩

@[simp] theorem toNeighborhood_representative {k : Knot} (d : IntrinsicNeatDiskWitness k) :
    d.toNeighborhood.representative = d.representative := rfl

@[simp] theorem ofNeighborhood_representative {k : Knot} (d : NeatDiskWitness k) :
    (ofNeighborhood d).representative = d.representative := rfl

@[simp] theorem toNeighborhood_total_count {k : Knot} (d : IntrinsicNeatDiskWitness k) :
    neatTotalDoublePointCount d.toNeighborhood.disk = intrinsicNeatTotalDoublePointCount d.disk :=
  IntrinsicNeatClaspNumber.toNeighborhood_total_count d.disk

@[simp] theorem toNeighborhood_positive_count {k : Knot} (d : IntrinsicNeatDiskWitness k) :
    neatPositiveDoublePointCount d.toNeighborhood.disk = intrinsicNeatPositiveDoublePointCount d.disk :=
  IntrinsicNeatClaspNumber.toNeighborhood_positive_count d.disk

@[simp] theorem ofNeighborhood_total_count {k : Knot} (d : NeatDiskWitness k) :
    intrinsicNeatTotalDoublePointCount (ofNeighborhood d).disk = neatTotalDoublePointCount d.disk :=
  IntrinsicNeatClaspNumber.ofNeighborhood_total_count d.disk

@[simp] theorem ofNeighborhood_positive_count {k : Knot} (d : NeatDiskWitness k) :
    intrinsicNeatPositiveDoublePointCount (ofNeighborhood d).disk = neatPositiveDoublePointCount d.disk :=
  IntrinsicNeatClaspNumber.ofNeighborhood_positive_count d.disk
end IntrinsicNeatDiskWitness

/-- The empty actual witness type has cost infinity. -/
def intrinsicLeastCount {k : Knot} (count : IntrinsicNeatDiskWitness k → ℕ) : ℕ∞ :=
  ⨅ d : IntrinsicNeatDiskWitness k, (count d : ℕ∞)

theorem intrinsicLeastCount_le {k : Knot} (count : IntrinsicNeatDiskWitness k → ℕ)
    (d : IntrinsicNeatDiskWitness k) : intrinsicLeastCount count ≤ (count d : ℕ∞) := iInf_le _ d

theorem le_intrinsicLeastCount_iff {k : Knot} (count : IntrinsicNeatDiskWitness k → ℕ) (n : ℕ∞) :
    n ≤ intrinsicLeastCount count ↔ ∀ d, n ≤ (count d : ℕ∞) := le_iInf_iff

def intrinsicNeatPositiveClaspCost (k : Knot) : ℕ∞ :=
  intrinsicLeastCount (fun d : IntrinsicNeatDiskWitness k => intrinsicNeatPositiveDoublePointCount d.disk)

def intrinsicNeatClaspCost (k : Knot) : ℕ∞ :=
  intrinsicLeastCount (fun d : IntrinsicNeatDiskWitness k => intrinsicNeatTotalDoublePointCount d.disk)

/-- Both inequalities range over every actual disk, using proved signed-count preservation. -/
theorem intrinsicNeatPositiveClaspCost_eq_neighborhoodNeat (k : Knot) :
    intrinsicNeatPositiveClaspCost k = neighborhoodNeatPositiveClaspCost k := by
  apply le_antisymm
  · unfold neighborhoodNeatPositiveClaspCost neatLeastCount
    apply le_iInf
    intro d
    exact (intrinsicLeastCount_le _ (IntrinsicNeatDiskWitness.ofNeighborhood d)).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) (IntrinsicNeatDiskWitness.ofNeighborhood_positive_count d))
  · unfold intrinsicNeatPositiveClaspCost intrinsicLeastCount
    apply le_iInf
    intro d
    exact (neatLeastCount_le _ d.toNeighborhood).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) d.toNeighborhood_positive_count)

theorem intrinsicNeatClaspCost_eq_neighborhoodNeat (k : Knot) :
    intrinsicNeatClaspCost k = neighborhoodNeatClaspCost k := by
  apply le_antisymm
  · unfold neighborhoodNeatClaspCost neatLeastCount
    apply le_iInf
    intro d
    exact (intrinsicLeastCount_le _ (IntrinsicNeatDiskWitness.ofNeighborhood d)).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) (IntrinsicNeatDiskWitness.ofNeighborhood_total_count d))
  · unfold intrinsicNeatClaspCost intrinsicLeastCount
    apply le_iInf
    intro d
    exact (neatLeastCount_le _ d.toNeighborhood).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) d.toNeighborhood_total_count)

theorem intrinsicNeatPositiveClaspCost_eq_collared (k : Knot) :
    intrinsicNeatPositiveClaspCost k = collaredPositiveClaspCost k :=
  (intrinsicNeatPositiveClaspCost_eq_neighborhoodNeat k).trans (neighborhoodNeatPositiveClaspCost_eq_collared k)

theorem intrinsicNeatClaspCost_eq_collared (k : Knot) : intrinsicNeatClaspCost k = collaredClaspCost k :=
  (intrinsicNeatClaspCost_eq_neighborhoodNeat k).trans (neighborhoodNeatClaspCost_eq_collared k)

theorem nonempty_intrinsicNeatDiskWitness (k : Knot) : Nonempty (IntrinsicNeatDiskWitness k) := by
  obtain ⟨d⟩ := nonempty_neatDiskWitness k
  exact ⟨IntrinsicNeatDiskWitness.ofNeighborhood d⟩

theorem intrinsicNeatPositiveClaspCost_ne_top (k : Knot) : intrinsicNeatPositiveClaspCost k ≠ ⊤ := by
  rw [intrinsicNeatPositiveClaspCost_eq_neighborhoodNeat]
  exact neighborhoodNeatPositiveClaspCost_ne_top k

theorem intrinsicNeatClaspCost_ne_top (k : Knot) : intrinsicNeatClaspCost k ≠ ⊤ := by
  rw [intrinsicNeatClaspCost_eq_neighborhoodNeat]
  exact neighborhoodNeatClaspCost_ne_top k

def intrinsicNeatPositiveClaspNumber (k : Knot) : ℕ := (intrinsicNeatPositiveClaspCost k).toNat

def intrinsicNeatClaspNumber (k : Knot) : ℕ := (intrinsicNeatClaspCost k).toNat

@[simp] theorem intrinsicNeatPositiveClaspNumber_cast (k : Knot) :
    (intrinsicNeatPositiveClaspNumber k : ℕ∞) = intrinsicNeatPositiveClaspCost k :=
  ENat.natCast_toNat (intrinsicNeatPositiveClaspCost_ne_top k)

@[simp] theorem intrinsicNeatClaspNumber_cast (k : Knot) :
    (intrinsicNeatClaspNumber k : ℕ∞) = intrinsicNeatClaspCost k :=
  ENat.natCast_toNat (intrinsicNeatClaspCost_ne_top k)

theorem intrinsicNeatPositiveClaspNumber_eq_neighborhoodNeat (k : Knot) :
    intrinsicNeatPositiveClaspNumber k = neighborhoodNeatPositiveClaspNumber k :=
  congrArg ENat.toNat (intrinsicNeatPositiveClaspCost_eq_neighborhoodNeat k)

theorem intrinsicNeatClaspNumber_eq_neighborhoodNeat (k : Knot) :
    intrinsicNeatClaspNumber k = neighborhoodNeatClaspNumber k :=
  congrArg ENat.toNat (intrinsicNeatClaspCost_eq_neighborhoodNeat k)

theorem intrinsicNeatPositiveClaspNumber_eq_collared (k : Knot) :
    intrinsicNeatPositiveClaspNumber k = collaredPositiveClaspNumber k :=
  congrArg ENat.toNat (intrinsicNeatPositiveClaspCost_eq_collared k)

theorem intrinsicNeatClaspNumber_eq_collared (k : Knot) : intrinsicNeatClaspNumber k = collaredClaspNumber k :=
  congrArg ENat.toNat (intrinsicNeatClaspCost_eq_collared k)

/-- An actual native minimizing disk, not an optimizer field. -/
def positiveIntrinsicNeatMinimizer (k : Knot) : IntrinsicNeatDiskWitness k :=
  IntrinsicNeatDiskWitness.ofNeighborhood (positiveNeatMinimizer k)

def totalIntrinsicNeatMinimizer (k : Knot) : IntrinsicNeatDiskWitness k :=
  IntrinsicNeatDiskWitness.ofNeighborhood (totalNeatMinimizer k)

@[simp] theorem positiveIntrinsicNeatMinimizer_count (k : Knot) :
    intrinsicNeatPositiveDoublePointCount (positiveIntrinsicNeatMinimizer k).disk =
      intrinsicNeatPositiveClaspNumber k := by
  rw [positiveIntrinsicNeatMinimizer, IntrinsicNeatDiskWitness.ofNeighborhood_positive_count,
    positiveNeatMinimizer_count, intrinsicNeatPositiveClaspNumber_eq_neighborhoodNeat]

@[simp] theorem totalIntrinsicNeatMinimizer_count (k : Knot) :
    intrinsicNeatTotalDoublePointCount (totalIntrinsicNeatMinimizer k).disk = intrinsicNeatClaspNumber k := by
  rw [totalIntrinsicNeatMinimizer, IntrinsicNeatDiskWitness.ofNeighborhood_total_count,
    totalNeatMinimizer_count, intrinsicNeatClaspNumber_eq_neighborhoodNeat]

theorem exists_positive_intrinsicNeat_minimizer (k : Knot) :
    ∃ d : IntrinsicNeatDiskWitness k,
      intrinsicNeatPositiveDoublePointCount d.disk = intrinsicNeatPositiveClaspNumber k :=
  ⟨positiveIntrinsicNeatMinimizer k, positiveIntrinsicNeatMinimizer_count k⟩

theorem exists_total_intrinsicNeat_minimizer (k : Knot) :
    ∃ d : IntrinsicNeatDiskWitness k,
      intrinsicNeatTotalDoublePointCount d.disk = intrinsicNeatClaspNumber k :=
  ⟨totalIntrinsicNeatMinimizer k, totalIntrinsicNeatMinimizer_count k⟩

theorem le_intrinsicNeatPositiveClaspCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ intrinsicNeatPositiveClaspCost k ↔
      ∀ K : Representative, mk K = k → ∀ D : IntrinsicNeatImmersedDisk K,
        n ≤ (intrinsicNeatPositiveDoublePointCount D : ℕ∞) := by
  rw [intrinsicNeatPositiveClaspCost, le_intrinsicLeastCount_iff]
  constructor
  · intro h K hK D
    exact h ⟨K, hK, D⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

theorem le_intrinsicNeatClaspCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ intrinsicNeatClaspCost k ↔
      ∀ K : Representative, mk K = k → ∀ D : IntrinsicNeatImmersedDisk K,
        n ≤ (intrinsicNeatTotalDoublePointCount D : ℕ∞) := by
  rw [intrinsicNeatClaspCost, le_intrinsicLeastCount_iff]
  constructor
  · intro h K hK D
    exact h ⟨K, hK, D⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

/-- Actual total zero is literal injectivity, via the exact count-preserving extension. -/
theorem intrinsicNeatTotalDoublePointCount_eq_zero_iff_injective {K : Representative}
    (D : IntrinsicNeatImmersedDisk K) : intrinsicNeatTotalDoublePointCount D = 0 ↔ Injective D.map := by
  rw [← toNeighborhood_total_count, neatTotalDoublePointCount_eq_zero_iff_injOn]
  constructor
  · intro hi p q hpq
    apply Subtype.ext
    exact hi p.property q.property (by simpa only [D.toNeighborhood_values] using hpq)
  · intro hi p hp q hq hpq
    have heq : D.map (⟨p, hp⟩ : Disk) = D.map (⟨q, hq⟩ : Disk) := by
      rw [← D.toNeighborhood_values (⟨p, hp⟩ : Disk), ← D.toNeighborhood_values (⟨q, hq⟩ : Disk)]
      exact hpq
    exact congrArg Subtype.val (hi heq)

theorem intrinsicNeatTotalDoublePointCount_eq_zero_iff_isSmoothEmbedding {K : Representative}
    (D : IntrinsicNeatImmersedDisk K) :
    intrinsicNeatTotalDoublePointCount D = 0 ↔ IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E4) ∞ D.map := by
  rw [intrinsicNeatTotalDoublePointCount_eq_zero_iff_injective]
  exact ⟨D.toIntrinsicProperImmersedDisk.isSmoothEmbedding_of_injective, fun h => h.isEmbedding.injective⟩

/-- Standard parameterized D2 slice witnesses; no general genus-zero classification. -/
def IntrinsicNeatSlice (k : Knot) : Prop :=
  ∃ K : Representative, mk K = k ∧ ∃ D : IntrinsicNeatImmersedDisk K,
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E4) ∞ D.map

theorem intrinsicNeatSlice_iff_neighborhoodNeatSlice (k : Knot) :
    IntrinsicNeatSlice k ↔ NeighborhoodNeatSlice k := by
  constructor
  · rintro ⟨K, hK, D, hD⟩
    have hz := (intrinsicNeatTotalDoublePointCount_eq_zero_iff_isSmoothEmbedding D).mpr hD
    exact ⟨K, hK, D.toNeighborhood,
      (neatTotalDoublePointCount_eq_zero_iff_injOn _).mp ((toNeighborhood_total_count D).trans hz)⟩
  · rintro ⟨K, hK, D, hD⟩
    have hz := (neatTotalDoublePointCount_eq_zero_iff_injOn D).mpr hD
    exact ⟨K, hK, IntrinsicNeatImmersedDisk.ofNeighborhood D,
      (intrinsicNeatTotalDoublePointCount_eq_zero_iff_isSmoothEmbedding _).mp
        ((ofNeighborhood_total_count D).trans hz)⟩

theorem intrinsicNeatSlice_iff_collaredSlice (k : Knot) : IntrinsicNeatSlice k ↔ CollaredSlice k :=
  (intrinsicNeatSlice_iff_neighborhoodNeatSlice k).trans (neighborhoodNeatSlice_iff_collaredSlice k)

theorem intrinsicNeatClaspCost_eq_zero_iff_slice (k : Knot) :
    intrinsicNeatClaspCost k = 0 ↔ IntrinsicNeatSlice k := by
  rw [intrinsicNeatClaspCost_eq_neighborhoodNeat, neighborhoodNeatClaspCost_eq_zero_iff_neatSlice,
    intrinsicNeatSlice_iff_neighborhoodNeatSlice]

end KnotHolonomy.Geometry.IntrinsicNeatClaspNumber

