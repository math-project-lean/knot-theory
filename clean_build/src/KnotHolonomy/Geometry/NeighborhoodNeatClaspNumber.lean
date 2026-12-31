import KnotHolonomy.Geometry.NeatDiskCollarStraightening
import KnotHolonomy.Geometry.NaturalClaspNumber
import KnotHolonomy.Geometry.StandardDiskImmersion

/-!
# Clasp costs over all actual neighborhood-neat disks

These infima range over every actual representative and every actual
neighborhood-neat disk. The proved inclusion and actual collar straightening
identify their costs with the frozen collared costs. Actual finite minima and
zero-total embedded disks follow. Intrinsic C∞ to ambient-neighborhood extension
and a classical clasp-number identification remain separate obligations.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Geometry.NeighborhoodNeatClaspNumber
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeighborhoodImmersedDisk
open KnotHolonomy.Geometry.NeatDiskCollarStraightening
open KnotHolonomy.Geometry.ClaspNumber
open KnotHolonomy.Geometry.NaturalClaspNumber
open KnotHolonomy.Geometry.CollaredSliceDisk
open KnotHolonomy.Geometry.StandardDiskManifold
open KnotHolonomy.Geometry.StandardDiskAmbientSmooth
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- Literal actual total double-image count of a neighborhood-neat disk. -/
def neatTotalDoublePointCount {K : Representative} (D : NeighborhoodNeatImmersedDisk K) : ℕ :=
  (doubleImages D.map).ncard

/-- Literal actual positive double-image count, with the frozen actual determinant sign. -/
def neatPositiveDoublePointCount {K : Representative} (D : NeighborhoodNeatImmersedDisk K) : ℕ :=
  (positiveDoubleImages D.map).ncard

/-- Actual finiteness is a theorem, transported from the genuine constructed disk. -/
theorem neatDoubleImages_finite {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    (doubleImages D.map).Finite := by
  rw [← straighten_doubleImages D]
  exact (straighten D).finiteDoubleImages

theorem neatPositiveDoubleImages_finite {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    (positiveDoubleImages D.map).Finite :=
  (neatDoubleImages_finite D).subset (positiveDoubleImages_subset D.map)

theorem neatPositiveDoublePointCount_le_total {K : Representative}
    (D : NeighborhoodNeatImmersedDisk K) :
    neatPositiveDoublePointCount D ≤ neatTotalDoublePointCount D :=
  Set.ncard_le_ncard (positiveDoubleImages_subset D.map) (neatDoubleImages_finite D)

/-- Every actual knot representative and every actual neat disk is included. -/
structure NeatDiskWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  disk : NeighborhoodNeatImmersedDisk representative

namespace NeatDiskWitness
/-- The actual collared-to-neat inclusion retains the literal map. -/
def ofCollared {k : Knot} (d : DiskWitness k) : NeatDiskWitness k :=
  ⟨d.representative, d.knot_eq, NeighborhoodNeatImmersedDisk.ofCollared d.disk⟩

/-- The reverse witness transport is the genuine actual collar construction. -/
def toCollared {k : Knot} (d : NeatDiskWitness k) : DiskWitness k :=
  ⟨d.representative, d.knot_eq, straighten d.disk⟩

@[simp] theorem ofCollared_total_count {k : Knot} (d : DiskWitness k) :
    neatTotalDoublePointCount (ofCollared d).disk = totalDoublePointCount d.disk := rfl

@[simp] theorem ofCollared_positive_count {k : Knot} (d : DiskWitness k) :
    neatPositiveDoublePointCount (ofCollared d).disk = positiveDoublePointCount d.disk := rfl

@[simp] theorem toCollared_total_count {k : Knot} (d : NeatDiskWitness k) :
    totalDoublePointCount (toCollared d).disk = neatTotalDoublePointCount d.disk :=
  straighten_totalDoublePointCount d.disk

@[simp] theorem toCollared_positive_count {k : Knot} (d : NeatDiskWitness k) :
    positiveDoublePointCount (toCollared d).disk = neatPositiveDoublePointCount d.disk :=
  straighten_positiveDoublePointCount d.disk
end NeatDiskWitness

/-- Actual extended infimum; the empty witness type has value infinity. -/
def neatLeastCount {k : Knot} (count : NeatDiskWitness k → ℕ) : ℕ∞ :=
  ⨅ d : NeatDiskWitness k, (count d : ℕ∞)

theorem neatLeastCount_le {k : Knot} (count : NeatDiskWitness k → ℕ) (d : NeatDiskWitness k) :
    neatLeastCount count ≤ (count d : ℕ∞) := iInf_le _ d

theorem le_neatLeastCount_iff {k : Knot} (count : NeatDiskWitness k → ℕ) (n : ℕ∞) :
    n ≤ neatLeastCount count ↔ ∀ d, n ≤ (count d : ℕ∞) := le_iInf_iff

theorem neatLeastCount_ne_top_iff {k : Knot} (count : NeatDiskWitness k → ℕ) :
    neatLeastCount count ≠ ⊤ ↔ Nonempty (NeatDiskWitness k) := ENat.iInf_natCast_ne_top

theorem neatLeastCount_eq_top_iff {k : Knot} (count : NeatDiskWitness k → ℕ) :
    neatLeastCount count = ⊤ ↔ IsEmpty (NeatDiskWitness k) := by
  rw [← not_nonempty_iff, ← neatLeastCount_ne_top_iff count]
  exact not_not.symm

/-- Positive cost over all actual neighborhood-neat disk witnesses. -/
def neighborhoodNeatPositiveClaspCost (k : Knot) : ℕ∞ :=
  neatLeastCount (fun d : NeatDiskWitness k => neatPositiveDoublePointCount d.disk)

/-- Total cost over precisely the same all-representative actual witness class. -/
def neighborhoodNeatClaspCost (k : Knot) : ℕ∞ :=
  neatLeastCount (fun d : NeatDiskWitness k => neatTotalDoublePointCount d.disk)

/-- Both infimum inequalities use proved actual witness maps, without model assumptions. -/
theorem neighborhoodNeatPositiveClaspCost_eq_collared (k : Knot) :
    neighborhoodNeatPositiveClaspCost k = collaredPositiveClaspCost k := by
  apply le_antisymm
  · unfold collaredPositiveClaspCost leastCount
    apply le_iInf
    intro d
    exact (neatLeastCount_le _ (NeatDiskWitness.ofCollared d)).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) (NeatDiskWitness.ofCollared_positive_count d))
  · unfold neighborhoodNeatPositiveClaspCost neatLeastCount
    apply le_iInf
    intro d
    exact (leastCount_le _ (NeatDiskWitness.toCollared d)).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) (NeatDiskWitness.toCollared_positive_count d))

theorem neighborhoodNeatClaspCost_eq_collared (k : Knot) :
    neighborhoodNeatClaspCost k = collaredClaspCost k := by
  apply le_antisymm
  · unfold collaredClaspCost leastCount
    apply le_iInf
    intro d
    exact (neatLeastCount_le _ (NeatDiskWitness.ofCollared d)).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) (NeatDiskWitness.ofCollared_total_count d))
  · unfold neighborhoodNeatClaspCost neatLeastCount
    apply le_iInf
    intro d
    exact (leastCount_le _ (NeatDiskWitness.toCollared d)).trans_eq
      (congrArg (fun n : ℕ => (n : ℕ∞)) (NeatDiskWitness.toCollared_total_count d))

theorem neighborhoodNeatPositiveClaspCost_le_total (k : Knot) :
    neighborhoodNeatPositiveClaspCost k ≤ neighborhoodNeatClaspCost k := by
  rw [neighborhoodNeatPositiveClaspCost_eq_collared, neighborhoodNeatClaspCost_eq_collared]
  exact collaredPositiveClaspCost_le_collaredClaspCost k

/-- Actual crossing-path disks already give actual neat witnesses for every knot. -/
theorem nonempty_neatDiskWitness (k : Knot) : Nonempty (NeatDiskWitness k) := by
  obtain ⟨d⟩ := KnotHolonomy.Geometry.ClaspUpperBound.nonempty_diskWitness k
  exact ⟨NeatDiskWitness.ofCollared d⟩

/-- Finiteness is proved before taking toNat, so infinity is never converted to zero. -/
theorem neighborhoodNeatPositiveClaspCost_ne_top (k : Knot) :
    neighborhoodNeatPositiveClaspCost k ≠ ⊤ := by
  rw [neighborhoodNeatPositiveClaspCost_eq_collared]
  exact KnotHolonomy.Geometry.ClaspUpperBound.collaredPositiveClaspCost_ne_top k

theorem neighborhoodNeatClaspCost_ne_top (k : Knot) : neighborhoodNeatClaspCost k ≠ ⊤ := by
  rw [neighborhoodNeatClaspCost_eq_collared]
  exact KnotHolonomy.Geometry.ClaspUpperBound.collaredClaspCost_ne_top k

/-- Natural value of the already proved finite positive cost. -/
def neighborhoodNeatPositiveClaspNumber (k : Knot) : ℕ := (neighborhoodNeatPositiveClaspCost k).toNat

/-- Natural value of the already proved finite total cost. -/
def neighborhoodNeatClaspNumber (k : Knot) : ℕ := (neighborhoodNeatClaspCost k).toNat

@[simp] theorem neighborhoodNeatPositiveClaspNumber_cast (k : Knot) :
    (neighborhoodNeatPositiveClaspNumber k : ℕ∞) = neighborhoodNeatPositiveClaspCost k :=
  ENat.natCast_toNat (neighborhoodNeatPositiveClaspCost_ne_top k)

@[simp] theorem neighborhoodNeatClaspNumber_cast (k : Knot) :
    (neighborhoodNeatClaspNumber k : ℕ∞) = neighborhoodNeatClaspCost k :=
  ENat.natCast_toNat (neighborhoodNeatClaspCost_ne_top k)

theorem neighborhoodNeatPositiveClaspNumber_eq_collared (k : Knot) :
    neighborhoodNeatPositiveClaspNumber k = collaredPositiveClaspNumber k :=
  congrArg ENat.toNat (neighborhoodNeatPositiveClaspCost_eq_collared k)

theorem neighborhoodNeatClaspNumber_eq_collared (k : Knot) :
    neighborhoodNeatClaspNumber k = collaredClaspNumber k :=
  congrArg ENat.toNat (neighborhoodNeatClaspCost_eq_collared k)

/-- An actual minimizing neat disk is the actual collared minimizer included as neat. -/
def positiveNeatMinimizer (k : Knot) : NeatDiskWitness k :=
  NeatDiskWitness.ofCollared (NaturalClaspNumber.positiveMinimizer k)

def totalNeatMinimizer (k : Knot) : NeatDiskWitness k :=
  NeatDiskWitness.ofCollared (NaturalClaspNumber.totalMinimizer k)

@[simp] theorem positiveNeatMinimizer_count (k : Knot) :
    neatPositiveDoublePointCount (positiveNeatMinimizer k).disk = neighborhoodNeatPositiveClaspNumber k := by
  rw [positiveNeatMinimizer, NeatDiskWitness.ofCollared_positive_count,
    NaturalClaspNumber.positiveMinimizer_count, neighborhoodNeatPositiveClaspNumber_eq_collared]

@[simp] theorem totalNeatMinimizer_count (k : Knot) :
    neatTotalDoublePointCount (totalNeatMinimizer k).disk = neighborhoodNeatClaspNumber k := by
  rw [totalNeatMinimizer, NeatDiskWitness.ofCollared_total_count,
    NaturalClaspNumber.totalMinimizer_count, neighborhoodNeatClaspNumber_eq_collared]

theorem exists_positive_neat_minimizer (k : Knot) :
    ∃ d : NeatDiskWitness k, neatPositiveDoublePointCount d.disk = neighborhoodNeatPositiveClaspNumber k :=
  ⟨positiveNeatMinimizer k, positiveNeatMinimizer_count k⟩

theorem exists_total_neat_minimizer (k : Knot) :
    ∃ d : NeatDiskWitness k, neatTotalDoublePointCount d.disk = neighborhoodNeatClaspNumber k :=
  ⟨totalNeatMinimizer k, totalNeatMinimizer_count k⟩

theorem neighborhoodNeatPositiveClaspNumber_le_diskWitness {k : Knot} (d : NeatDiskWitness k) :
    neighborhoodNeatPositiveClaspNumber k ≤ neatPositiveDoublePointCount d.disk := by
  apply ENat.natCast_le_natCast.mp
  rw [neighborhoodNeatPositiveClaspNumber_cast]
  exact neatLeastCount_le _ d

theorem neighborhoodNeatClaspNumber_le_diskWitness {k : Knot} (d : NeatDiskWitness k) :
    neighborhoodNeatClaspNumber k ≤ neatTotalDoublePointCount d.disk := by
  apply ENat.natCast_le_natCast.mp
  rw [neighborhoodNeatClaspNumber_cast]
  exact neatLeastCount_le _ d

theorem positiveNeatMinimizer_minimal (k : Knot) (d : NeatDiskWitness k) :
    neatPositiveDoublePointCount (positiveNeatMinimizer k).disk ≤ neatPositiveDoublePointCount d.disk := by
  rw [positiveNeatMinimizer_count]
  exact neighborhoodNeatPositiveClaspNumber_le_diskWitness d

theorem totalNeatMinimizer_minimal (k : Knot) (d : NeatDiskWitness k) :
    neatTotalDoublePointCount (totalNeatMinimizer k).disk ≤ neatTotalDoublePointCount d.disk := by
  rw [totalNeatMinimizer_count]
  exact neighborhoodNeatClaspNumber_le_diskWitness d

theorem neighborhoodNeatPositiveClaspCost_le_unknottingCost (k : Knot) :
    neighborhoodNeatPositiveClaspCost k ≤ unknottingCost k := by
  rw [neighborhoodNeatPositiveClaspCost_eq_collared]
  exact KnotHolonomy.Geometry.ClaspUpperBound.collaredPositiveClaspCost_le_unknottingCost k

theorem neighborhoodNeatClaspCost_le_unknottingCost (k : Knot) :
    neighborhoodNeatClaspCost k ≤ unknottingCost k := by
  rw [neighborhoodNeatClaspCost_eq_collared]
  exact KnotHolonomy.Geometry.ClaspUpperBound.collaredClaspCost_le_unknottingCost k

theorem neighborhood_neat_number_chain (k : Knot) :
    neighborhoodNeatPositiveClaspNumber k ≤ neighborhoodNeatClaspNumber k ∧
      neighborhoodNeatClaspNumber k ≤ geometricUnknottingNumber k := by
  rw [neighborhoodNeatPositiveClaspNumber_eq_collared, neighborhoodNeatClaspNumber_eq_collared]
  exact collared_number_chain k

/-- The actual selected natural minimum also attains the exact extended cost. -/
theorem positiveNeatMinimizer_cost (k : Knot) :
    (neatPositiveDoublePointCount (positiveNeatMinimizer k).disk : ℕ∞) = neighborhoodNeatPositiveClaspCost k := by
  rw [positiveNeatMinimizer_count, neighborhoodNeatPositiveClaspNumber_cast]

theorem totalNeatMinimizer_cost (k : Knot) :
    (neatTotalDoublePointCount (totalNeatMinimizer k).disk : ℕ∞) = neighborhoodNeatClaspCost k := by
  rw [totalNeatMinimizer_count, neighborhoodNeatClaspNumber_cast]

/-- A finite upper bound is equivalent to an actual disk attaining such a bound. -/
theorem neighborhoodNeatPositiveClaspCost_le_nat_iff (k : Knot) (n : ℕ) :
    neighborhoodNeatPositiveClaspCost k ≤ (n : ℕ∞) ↔
      ∃ K : Representative, mk K = k ∧ ∃ D : NeighborhoodNeatImmersedDisk K,
        neatPositiveDoublePointCount D ≤ n := by
  constructor
  · intro h
    rw [← positiveNeatMinimizer_cost k] at h
    exact ⟨(positiveNeatMinimizer k).representative, (positiveNeatMinimizer k).knot_eq,
      (positiveNeatMinimizer k).disk, ENat.natCast_le_natCast.mp h⟩
  · rintro ⟨K, hK, D, hD⟩
    exact (neatLeastCount_le _ (⟨K, hK, D⟩ : NeatDiskWitness k)).trans
      (ENat.natCast_le_natCast.mpr hD)

theorem neighborhoodNeatClaspCost_le_nat_iff (k : Knot) (n : ℕ) :
    neighborhoodNeatClaspCost k ≤ (n : ℕ∞) ↔
      ∃ K : Representative, mk K = k ∧ ∃ D : NeighborhoodNeatImmersedDisk K,
        neatTotalDoublePointCount D ≤ n := by
  constructor
  · intro h
    rw [← totalNeatMinimizer_cost k] at h
    exact ⟨(totalNeatMinimizer k).representative, (totalNeatMinimizer k).knot_eq,
      (totalNeatMinimizer k).disk, ENat.natCast_le_natCast.mp h⟩
  · rintro ⟨K, hK, D, hD⟩
    exact (neatLeastCount_le _ (⟨K, hK, D⟩ : NeatDiskWitness k)).trans
      (ENat.natCast_le_natCast.mpr hD)

/-- A lower bound quantifies over all representatives and all actual neat disks. -/
theorem le_neighborhoodNeatPositiveClaspCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ neighborhoodNeatPositiveClaspCost k ↔
      ∀ K : Representative, mk K = k → ∀ D : NeighborhoodNeatImmersedDisk K,
        n ≤ (neatPositiveDoublePointCount D : ℕ∞) := by
  rw [neighborhoodNeatPositiveClaspCost, le_neatLeastCount_iff]
  constructor
  · intro h K hK D
    exact h ⟨K, hK, D⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

theorem le_neighborhoodNeatClaspCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ neighborhoodNeatClaspCost k ↔
      ∀ K : Representative, mk K = k → ∀ D : NeighborhoodNeatImmersedDisk K,
        n ≤ (neatTotalDoublePointCount D : ℕ∞) := by
  rw [neighborhoodNeatClaspCost, le_neatLeastCount_iff]
  constructor
  · intro h K hK D
    exact h ⟨K, hK, D⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

/-- Literal norm-one boundary values separate boundary and interior collisions. -/
theorem neat_map_norm_eq_one_of_source_norm_eq_one {K : Representative}
    (D : NeighborhoodNeatImmersedDisk K) (p : E2) (hp : ‖p‖ = 1) : ‖D.map p‖ = 1 := by
  obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hp
  rw [D.boundary_eq, ambientKnot_norm]

/-- No interior double images is equivalent to actual closed-disk injectivity. -/
theorem neatDoubleImages_eq_empty_iff_injOn {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    doubleImages D.map = ∅ ↔ InjOn D.map closedD2 := by
  constructor
  · intro h p hp q hq hpq
    have hpN : ‖p‖ ≤ 1 := by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using hp
    have hqN : ‖q‖ ≤ 1 := by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using hq
    rcases lt_or_eq_of_le hpN with hpL | hpE <;> rcases lt_or_eq_of_le hqN with hqL | hqE
    · by_contra hne
      have hpI : p ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hpL
      have hqI : q ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hqL
      have hx : D.map p ∈ doubleImages D.map := ⟨p, hpI, q, hqI, hne, rfl, hpq.symm⟩
      rw [h] at hx
      exact hx
    · have hpI : p ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hpL
      have hn := D.interior_mem p hpI
      have he := neat_map_norm_eq_one_of_source_norm_eq_one D q hqE
      rw [hpq, he] at hn
      exact (lt_irrefl _ hn).elim
    · have hqI : q ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hqL
      have hn := D.interior_mem q hqI
      have he := neat_map_norm_eq_one_of_source_norm_eq_one D p hpE
      rw [← hpq, he] at hn
      exact (lt_irrefl _ hn).elim
    · obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hpE
      obtain ⟨w, rfl⟩ := exists_circlePoint_of_norm_eq_one q hqE
      rw [D.boundary_eq, D.boundary_eq] at hpq
      have hk : K z = K w := Subtype.ext hpq
      exact congrArg circlePoint (K.isEmbedding.injective hk)
  · intro hi
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨p, hp, q, hq, hne, hpx, hqx⟩
    exact hne (hi (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq) (hpx.trans hqx.symm))

theorem neatTotalDoublePointCount_eq_zero_iff_injOn {K : Representative}
    (D : NeighborhoodNeatImmersedDisk K) : neatTotalDoublePointCount D = 0 ↔ InjOn D.map closedD2 := by
  rw [neatTotalDoublePointCount, Set.ncard_eq_zero (neatDoubleImages_finite D), neatDoubleImages_eq_empty_iff_injOn]

/-- Literal restriction to the actual closed standard disk. -/
def neatClosedDiskMap {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    {p : E2 // p ∈ closedD2} → E4 := fun p => D.map p

/-- Compactness and actual neighborhood smoothness turn injectivity into a closed embedding. -/
theorem neatClosedDiskMap_isClosedEmbedding_of_injOn {K : Representative}
    (D : NeighborhoodNeatImmersedDisk K) (hi : InjOn D.map closedD2) :
    IsClosedEmbedding (neatClosedDiskMap D) := by
  let : CompactSpace {p : E2 // p ∈ closedD2} := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E2) 1)
  have hCont : Continuous (neatClosedDiskMap D) :=
    (continuousOn_iff_continuous_domRestrict).mp (D.smooth.continuousOn.mono D.closedD2_subset)
  apply hCont.isClosedEmbedding
  intro p q h
  exact Subtype.ext (hi p.property q.property h)

theorem neatTotalDoublePointCount_eq_zero_iff_isClosedEmbedding {K : Representative}
    (D : NeighborhoodNeatImmersedDisk K) :
    neatTotalDoublePointCount D = 0 ↔ IsClosedEmbedding (neatClosedDiskMap D) := by
  rw [neatTotalDoublePointCount_eq_zero_iff_injOn]
  constructor
  · exact neatClosedDiskMap_isClosedEmbedding_of_injOn D
  · intro h p hp q hq hpq
    have heq := h.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq
    exact congrArg Subtype.val heq

/-- Actual native strong embedding uses the frozen IFT normal forms, including the boundary. -/
theorem neatTotalDoublePointCount_eq_zero_iff_isSmoothEmbedding {K : Representative}
    (D : NeighborhoodNeatImmersedDisk K) :
    neatTotalDoublePointCount D = 0 ↔
      IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (intrinsicMap D.toNeighborhoodProperImmersedDisk) := by
  rw [neatTotalDoublePointCount_eq_zero_iff_injOn]
  constructor
  · exact StandardDiskImmersion.intrinsicMap_isSmoothEmbedding_of_injOn D.toNeighborhoodProperImmersedDisk
  · intro h p hp q hq hpq
    have heq := h.isEmbedding.injective (a₁ := (⟨p, hp⟩ : Disk)) (a₂ := (⟨q, hq⟩ : Disk)) hpq
    exact congrArg Subtype.val heq

/-- Embedded neighborhood-neat disks, with all actual knot representatives included. -/
def NeighborhoodNeatSlice (k : Knot) : Prop :=
  ∃ K : Representative, mk K = k ∧ ∃ D : NeighborhoodNeatImmersedDisk K, InjOn D.map closedD2

/-- The concrete model comparison preserves the zero-total embedded condition. -/
theorem neighborhoodNeatSlice_iff_collaredSlice (k : Knot) : NeighborhoodNeatSlice k ↔ CollaredSlice k := by
  constructor
  · rintro ⟨K, hK, D, hi⟩
    have hZero := (neatTotalDoublePointCount_eq_zero_iff_injOn D).mpr hi
    have hCount : totalDoublePointCount (straighten D) = 0 :=
      (straighten_totalDoublePointCount D).trans hZero
    exact ⟨K, hK, straighten D, (totalDoublePointCount_eq_zero_iff_injOn (straighten D)).mp hCount⟩
  · rintro ⟨K, hK, D, hi⟩
    exact ⟨K, hK, NeighborhoodNeatImmersedDisk.ofCollared D, hi⟩

theorem neighborhoodNeatClaspCost_eq_zero_iff_neatSlice (k : Knot) :
    neighborhoodNeatClaspCost k = 0 ↔ NeighborhoodNeatSlice k := by
  rw [neighborhoodNeatClaspCost_eq_collared, totalCost_eq_zero_iff_collaredSlice,
    neighborhoodNeatSlice_iff_collaredSlice]

theorem neighborhoodNeatClaspNumber_eq_zero_iff_neatSlice (k : Knot) :
    neighborhoodNeatClaspNumber k = 0 ↔ NeighborhoodNeatSlice k := by
  rw [neighborhoodNeatClaspNumber_eq_collared, collaredClaspNumber_eq_zero_iff_collaredSlice,
    neighborhoodNeatSlice_iff_collaredSlice]

/-- Positive zero means an actual disk without positive images; total images may remain. -/
theorem neighborhoodNeatPositiveClaspNumber_eq_zero_iff_exists_zero_positive_disk (k : Knot) :
    neighborhoodNeatPositiveClaspNumber k = 0 ↔
      ∃ K : Representative, mk K = k ∧ ∃ D : NeighborhoodNeatImmersedDisk K,
        neatPositiveDoublePointCount D = 0 := by
  constructor
  · intro h
    let d := positiveNeatMinimizer k
    exact ⟨d.representative, d.knot_eq, d.disk, (positiveNeatMinimizer_count k).trans h⟩
  · rintro ⟨K, hK, D, hD⟩
    apply Nat.eq_zero_of_le_zero
    simpa only [hD] using neighborhoodNeatPositiveClaspNumber_le_diskWitness (⟨K, hK, D⟩ : NeatDiskWitness k)

@[simp] theorem neighborhoodNeatPositiveClaspNumber_unknot : neighborhoodNeatPositiveClaspNumber unknot = 0 := by
  rw [neighborhoodNeatPositiveClaspNumber_eq_collared, collaredPositiveClaspNumber_unknot]

@[simp] theorem neighborhoodNeatClaspNumber_unknot : neighborhoodNeatClaspNumber unknot = 0 := by
  rw [neighborhoodNeatClaspNumber_eq_collared, collaredClaspNumber_unknot]

end KnotHolonomy.Geometry.NeighborhoodNeatClaspNumber