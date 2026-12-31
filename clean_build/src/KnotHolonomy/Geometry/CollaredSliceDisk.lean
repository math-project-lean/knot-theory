import KnotHolonomy.Geometry.ClaspNumber

/-! The zero total count is equivalent to actual injectivity on the closed disk.
This concerns the explicit frozen collar/Euclidean-extension model. Identifying
it with every customary smooth boundary-manifold slice disk is a separate theorem. -/
noncomputable section
namespace KnotHolonomy.Geometry.CollaredSliceDisk
open Set Function
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.ClaspNumber

theorem map_norm_eq_one_of_source_norm_eq_one {K : Representative}
    (D : ImmersedDisk K) (p : E2) (hp : ‖p‖ = 1) : ‖D.map p‖ = 1 := by
  obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hp
  rw [D.boundary_eq, ambientKnot_norm]

theorem doubleImages_eq_empty_iff_injOn {K : Representative} (D : ImmersedDisk K) :
    doubleImages D.map = ∅ ↔ InjOn D.map closedD2 := by
  constructor
  · intro h p hp q hq hpq
    have hpN : ‖p‖ ≤ 1 := by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using hp
    have hqN : ‖q‖ ≤ 1 := by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using hq
    rcases lt_or_eq_of_le hpN with hpL | hpE <;>
      rcases lt_or_eq_of_le hqN with hqL | hqE
    · by_contra hne
      have hpI : p ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hpL
      have hqI : q ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hqL
      have hx : D.map p ∈ doubleImages D.map := ⟨p, hpI, q, hqI, hne, rfl, hpq.symm⟩
      rw [h] at hx
      exact hx
    · have hpI : p ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hpL
      have hn := D.interior_mem p hpI
      have he := map_norm_eq_one_of_source_norm_eq_one D q hqE
      rw [hpq, he] at hn
      exact (lt_irrefl _ hn).elim
    · have hqI : q ∈ interiorD2 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hqL
      have hn := D.interior_mem q hqI
      have he := map_norm_eq_one_of_source_norm_eq_one D p hpE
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
    exact hne (hi (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq)
      (hpx.trans hqx.symm))

theorem totalDoublePointCount_eq_zero_iff_injOn {K : Representative} (D : ImmersedDisk K) :
    totalDoublePointCount D = 0 ↔ InjOn D.map closedD2 := by
  rw [totalDoublePointCount, Set.ncard_eq_zero D.finiteDoubleImages,
    doubleImages_eq_empty_iff_injOn]

/-- Slice in the actual collared extension model, with all knot representatives included. -/
def CollaredSlice (k : Knot) : Prop :=
  ∃ K : Representative, mk K = k ∧ ∃ D : ImmersedDisk K, InjOn D.map closedD2

theorem totalCost_eq_zero_iff_collaredSlice (k : Knot) :
    collaredClaspCost k = 0 ↔ CollaredSlice k := by
  rw [← le_zero_iff]
  change collaredClaspCost k ≤ ((0 : ℕ) : ℕ∞) ↔ _
  rw [totalCost_le_nat_iff]
  constructor
  · rintro ⟨K, hK, D, hD⟩
    exact ⟨K, hK, D, (totalDoublePointCount_eq_zero_iff_injOn D).mp (Nat.eq_zero_of_le_zero hD)⟩
  · rintro ⟨K, hK, D, hD⟩
    exact ⟨K, hK, D, ((totalDoublePointCount_eq_zero_iff_injOn D).mpr hD).le⟩

theorem unknot_collaredSlice : CollaredSlice unknot :=
  (totalCost_eq_zero_iff_collaredSlice unknot).mp totalCost_unknot

end KnotHolonomy.Geometry.CollaredSliceDisk
