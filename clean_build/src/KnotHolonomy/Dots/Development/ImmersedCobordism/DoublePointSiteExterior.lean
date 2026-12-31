import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointSiteCounts

/-!
# Actual compact embedded exterior after removing the disjoint double-point sites

These are literal subsets and the actual original map with the inherited topology.
No new smooth boundary atlas, blow-up or proper-transform claim is made here.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The literal union of the disjoint open coordinate-ball images. -/
def doublePointSiteUnion (d : ImmersedDisk K) : Set E4 :=
  ⋃ y : ActualDoublePoint d, (disjointDoublePointSites d y).ambientOpen

theorem doublePointSiteUnion_isOpen (d : ImmersedDisk K) : IsOpen (doublePointSiteUnion d) :=
  isOpen_iUnion (fun y => (disjointDoublePointSites d y).ambientOpen_isOpen)

/-- The full union of closed sites is compact and interior to the existing shell. -/
theorem doublePointClosedSites_isCompact (d : ImmersedDisk K) :
    IsCompact (⋃ y : ActualDoublePoint d, (disjointDoublePointSites d y).ambientClosed) :=
  isCompact_iUnion (fun y => (disjointDoublePointSites d y).ambientClosed_isCompact)

theorem doublePointClosedSites_subset_interior (d : ImmersedDisk K) :
    (⋃ y : ActualDoublePoint d, (disjointDoublePointSites d y).ambientClosed) ⊆
      interior (PuncturedSpace d) :=
  iUnion_subset (fun y => (disjointDoublePointSites d y).ambientClosed_subset_interior)

theorem double_images_outside_sites_empty (d : ImmersedDisk K) :
    doubleImages d.map \ doublePointSiteUnion d = ∅ :=
  sdiff_eq_empty.mpr (double_images_subset_site_union d)

/-- The exact full-disk inverse image of the entire open-site union. -/
theorem doublePointSiteUnion_preimage (d : ImmersedDisk K) :
    (d.map ⁻¹' doublePointSiteUnion d) ∩ closedD2 =
      ⋃ y : ActualDoublePoint d,
        Metric.ball (disjointDoublePointSites d y).first (disjointDoublePointSites d y).radius ∪
        Metric.ball (disjointDoublePointSites d y).second (disjointDoublePointSites d y).radius := by
  unfold doublePointSiteUnion
  rw [preimage_iUnion, iUnion_inter]
  congr 1
  funext y
  exact (disjointDoublePointSites d y).preimage_ambientOpen

/-- The literal ambient shell after deleting all the constructed open sites. -/
def doublePointAmbientExterior (d : ImmersedDisk K) : Set E4 :=
  PuncturedSpace d \ doublePointSiteUnion d

theorem doublePointAmbientExterior_isCompact (d : ImmersedDisk K) :
    IsCompact (doublePointAmbientExterior d) :=
  (ambientPuncturedBall_isCompact _ (punctureGeometry d).chart_ball).diff
    (doublePointSiteUnion_isOpen d)

/-- The old outgoing/incoming ambient boundary spheres are untouched by these
strictly interior closed sites. Their existing orientation conventions persist. -/
theorem puncturedSpace_frontier_subset_exterior (d : ImmersedDisk K) :
    frontier (PuncturedSpace d) ⊆ doublePointAmbientExterior d := by
  intro z hz
  refine ⟨(ambientPuncturedBall_isCompact _ (punctureGeometry d).chart_ball).isClosed.frontier_subset hz, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := mem_iUnion.mp h
  exact hz.2 ((disjointDoublePointSites d y).ambientClosed_subset_interior
    ((disjointDoublePointSites d y).ambientOpen_subset_closed hy))

/-- Actual source exterior, deleting the ambient sites through the original map. -/
def doublePointSourceExterior (d : ImmersedDisk K) : Set E2 :=
  PuncturedSource d \ d.map ⁻¹' doublePointSiteUnion d

theorem doublePointSourceExterior_isCompact (d : ImmersedDisk K) :
    IsCompact (doublePointSourceExterior d) :=
  (puncturedDomain_isCompact _ _).diff
    ((doublePointSiteUnion_isOpen d).preimage d.smooth.continuous)

/-- Both previously constructed source boundary circles remain in the actual
exterior. This uses the full-domain preimage theorem, excluding any other sheet. -/
theorem puncturedSource_frontier_subset_exterior (d : ImmersedDisk K) :
    frontier (PuncturedSource d) ⊆ doublePointSourceExterior d := by
  intro p hp
  have hpS : p ∈ PuncturedSource d := (puncturedDomain_isCompact _ _).isClosed.frontier_subset hp
  refine ⟨hpS, ?_⟩
  intro him
  obtain ⟨y, hy⟩ := mem_iUnion.mp him
  have hc : p ∈ (disjointDoublePointSites d y).sourceClosed := by
    rw [← (disjointDoublePointSites d y).preimage_ambientClosed]
    exact ⟨(disjointDoublePointSites d y).ambientOpen_subset_closed hy, hpS.1⟩
  exact hp.2 ((disjointDoublePointSites d y).sourceClosed_subset_interior hc)

/-- The unchanged map sends the actual source exterior into the actual ambient exterior. -/
theorem doublePointSourceExterior_image_subset (d : ImmersedDisk K) :
    d.map '' doublePointSourceExterior d ⊆ doublePointAmbientExterior d := by
  rintro z ⟨p, hp, rfl⟩
  exact ⟨(puncturedMap d ⟨p, hp.1⟩).property, hp.2⟩

/-- If two different points in the entire closed disk have the same image, both
are interior. This uses the actual boundary embedding, not only noTriple. -/
theorem distinct_closed_preimages_interior (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ closedD2) (hq : q ∈ closedD2) (hne : p ≠ q) (hpq : d.map p = d.map q) :
    p ∈ interiorD2 ∧ q ∈ interiorD2 := by
  by_cases hpi : p ∈ interiorD2
  · exact ⟨hpi, interior_of_closed_preimage d hpi hq hpq.symm⟩
  have hqi : q ∉ interiorD2 := fun h => hpi (interior_of_closed_preimage d h hp hpq)
  have hpn : ‖p‖ = 1 := by
    have hle : ‖p‖ ≤ 1 := by simpa [closedD2] using hp
    have hnlt : ¬ ‖p‖ < 1 := by simpa [interiorD2] using hpi
    exact le_antisymm hle (le_of_not_gt hnlt)
  have hqn : ‖q‖ = 1 := by
    have hle : ‖q‖ ≤ 1 := by simpa [closedD2] using hq
    have hnlt : ¬ ‖q‖ < 1 := by simpa [interiorD2] using hqi
    exact le_antisymm hle (le_of_not_gt hnlt)
  obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hpn
  obtain ⟨w, rfl⟩ := exists_circlePoint_of_norm_eq_one q hqn
  rw [d.boundary_eq, d.boundary_eq] at hpq
  have hzw : z = w := K.isEmbedding.injective (Subtype.ext hpq)
  exact (hne (congrArg circlePoint hzw)).elim

/-- There are no residual self-intersections anywhere in the compact exterior,
including its original boundary circles. -/
theorem doublePointSourceExterior_injOn (d : ImmersedDisk K) :
    InjOn d.map (doublePointSourceExterior d) := by
  intro p hp q hq heq
  by_contra hne
  have hpc : p ∈ closedD2 := hp.1.1
  have hqc : q ∈ closedD2 := hq.1.1
  obtain ⟨hpi, hqi⟩ := distinct_closed_preimages_interior d hpc hqc hne heq
  have hd : d.map p ∈ doubleImages d.map := ⟨p, hpi, q, hqi, hne, rfl, heq.symm⟩
  exact hp.2 (double_images_subset_site_union d hd)

/-- A genuine closed topological embedding of the literal compact exterior by the
original smooth Euclidean map. A smooth atlas on this further-cut source is later work. -/
theorem doublePointSourceExterior_isClosedEmbedding (d : ImmersedDisk K) :
    Topology.IsClosedEmbedding (fun q : doublePointSourceExterior d => d.map q) := by
  let : CompactSpace (doublePointSourceExterior d) :=
    isCompact_iff_compactSpace.mp (doublePointSourceExterior_isCompact d)
  exact (d.smooth.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun x y h => Subtype.ext (doublePointSourceExterior_injOn d x.property y.property h))

end KnotHolonomy.Dots.Development.ImmersedCobordism
