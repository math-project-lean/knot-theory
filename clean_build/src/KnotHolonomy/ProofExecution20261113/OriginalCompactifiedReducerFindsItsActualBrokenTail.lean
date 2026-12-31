import KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualBoundaryParity
import KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary
import KnotHolonomy.ProofExecution20261113.OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar

noncomputable section
open Set Filter
open scoped _root_.Topology BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactifiedReducerFindsItsActualBrokenTail

universe u w z

open OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision
  (actualAtlas ClosedChartArc leftEndpoint rightEndpoint openArc closedArc finiteSubdivision
    the_actual_closed_chart_arc_has_its_open_cell_and_endpoints
    the_same_original_compactification_has_its_finite_arc_subdivision)
open OriginalCompactifiedOrbitsHaveTheirActualBoundaryParity
  (incident boundaryVertices the_actual_vertices_have_their_one_or_two_incident_cells
    the_same_original_broken_boundary_is_finite_and_odd)
open OriginalASDRankedCompactificationHasItsExactBoundary
  (actualRankedBasis exactAtlas exactCollars distinguishedBoundary)
open OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar
  (ranked forwardProfiles the_same_forward_physical_profiles_enter_the_actual_ranked_windows)
open OriginalASDLongNeckGivesItsActualCollar (originalCollarCoordinate)

def joinsByCell {X : Type*} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    {k : ℕ} (cells : Fin k → ClosedChartArc chart) (x y : X) : Prop :=
  ∃ i, (x = leftEndpoint (cells i) ∧ y = rightEndpoint (cells i)) ∨
    (x = rightEndpoint (cells i) ∧ y = leftEndpoint (cells i))

def chosenVertices {X : Type*} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    {k : ℕ} (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x : X) : Finset X := by
  classical
  exact V.filter (fun y => Relation.ReflTransGen (joinsByCell cells) x y)

def chosenCells {X : Type*} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    {k : ℕ} (cells : Fin k → ClosedChartArc chart) (x : X) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => Relation.ReflTransGen (joinsByCell cells) x (leftEndpoint (cells i)))

def chosenRegion {X : Type*} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    {k : ℕ} (cells : Fin k → ClosedChartArc chart) (x : X) : Set X :=
  ⋃ i ∈ (chosenCells cells x : Set (Fin k)), closedArc (cells i)

def otherRegion {X : Type*} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    {k : ℕ} (cells : Fin k → ClosedChartArc chart) (x : X) : Set X :=
  ⋃ i ∈ (chosenCells cells x : Set (Fin k))ᶜ, closedArc (cells i)


private theorem mem_chosenVertex {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x y : X) :
    y ∈ chosenVertices V cells x ↔ y ∈ V ∧ Relation.ReflTransGen (joinsByCell cells) x y := by
  classical
  simp [chosenVertices]

private theorem mem_chosenCell {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (cells : Fin k → ClosedChartArc chart) (x : X) (i : Fin k) :
    i ∈ chosenCells cells x ↔
      Relation.ReflTransGen (joinsByCell cells) x (leftEndpoint (cells i)) := by
  classical
  simp [chosenCells]

private theorem mem_actualIncident {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (cells : Fin k → ClosedChartArc chart) (y : X) (i : Fin k) :
    i ∈ incident cells y ↔ y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i) := by
  classical
  simp [incident]

theorem the_same_actual_cell_has_its_reachable_two_endpoints :
    ∀ (X : Type u) [TopologicalSpace X] (chart : X → OpenPartialHomeomorph X NNReal)
      (k : ℕ) (cells : Fin k → ClosedChartArc chart) (x : X) (i : Fin k),
      (i ∈ chosenCells cells x ↔ Relation.ReflTransGen (joinsByCell cells) x (rightEndpoint (cells i))) ∧
      (Relation.ReflTransGen (joinsByCell cells) x (leftEndpoint (cells i)) ↔
        Relation.ReflTransGen (joinsByCell cells) x (rightEndpoint (cells i))) := by
  intro X _ chart k cells x i
  have hBoth :
      Relation.ReflTransGen (joinsByCell cells) x (leftEndpoint (cells i)) ↔
        Relation.ReflTransGen (joinsByCell cells) x (rightEndpoint (cells i)) :=
    ⟨fun h => h.tail ⟨i, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
  exact ⟨(mem_chosenCell cells x i).trans hBoth, hBoth⟩

private theorem chosen_iff_reachable_at_endpoint {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (cells : Fin k → ClosedChartArc chart) (x y : X) (i : Fin k)
    (hy : y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i)) :
    i ∈ chosenCells cells x ↔ Relation.ReflTransGen (joinsByCell cells) x y := by
  rcases hy with rfl | rfl
  · exact mem_chosenCell cells x i
  · exact (the_same_actual_cell_has_its_reachable_two_endpoints X chart k cells x i).1

private theorem left_in_closedArc {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart) :
    leftEndpoint a ∈ closedArc a :=
  ⟨a.lower, ⟨le_rfl, a.proper.le⟩, rfl⟩

private theorem right_in_closedArc {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart) :
    rightEndpoint a ∈ closedArc a :=
  ⟨a.upper, ⟨a.proper.le, le_rfl⟩, rfl⟩

private theorem openArc_subset_closedArc {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart) :
    openArc a ⊆ closedArc a :=
  image_mono Ioo_subset_Icc_self

private theorem compact_closed_arc_union {X : Type u} [TopologicalSpace X] [T2Space X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ} (cells : Fin k → ClosedChartArc chart)
    (I : Set (Fin k)) : IsCompact (⋃ i ∈ I, closedArc (cells i)) :=
  (Set.toFinite I).isCompact_biUnion fun i _ =>
    (the_actual_closed_chart_arc_has_its_open_cell_and_endpoints X chart (cells i)).1

private theorem mem_chosenRegion_iff {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (cells : Fin k → ClosedChartArc chart) (x y : X) :
    y ∈ chosenRegion cells x ↔ ∃ i ∈ chosenCells cells x, y ∈ closedArc (cells i) := by
  simp only [chosenRegion, mem_iUnion, Finset.mem_coe, exists_prop]

private theorem mem_otherRegion_iff {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (cells : Fin k → ClosedChartArc chart) (x y : X) :
    y ∈ otherRegion cells x ↔ ∃ i, i ∉ chosenCells cells x ∧ y ∈ closedArc (cells i) := by
  simp only [otherRegion, mem_iUnion, mem_compl_iff, Finset.mem_coe, exists_prop]

theorem the_same_chosen_cells_give_the_actual_clopen_region :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x : X),
      actualAtlas B chart → finiteSubdivision B arcs V cells → x ∈ V →
      chosenRegion cells x ∩ (V : Set X) = (chosenVertices V cells x : Set X) ∧
      chosenRegion cells x =
        (chosenVertices V cells x : Set X) ∪ (⋃ i ∈ (chosenCells cells x : Set (Fin k)), openArc (cells i)) ∧
      chosenRegion cells x = (otherRegion cells x)ᶜ ∧
      IsClopen (chosenRegion cells x) := by
  classical
  intro X _ _ chart B n k arcs V cells x hAtlas hSub _hxV
  have hDegrees := the_actual_vertices_have_their_one_or_two_incident_cells X chart B n k arcs V cells hAtlas hSub
  obtain ⟨_, _, _, hCells, hTop, hDisjoint, hUnion⟩ := hSub
  have hEveryVertex (y : X) (hy : y ∈ V) :
      ∃ i, y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i) := by
    have hPos : 0 < (incident cells y).card := by
      by_cases hB : y ∈ B
      · rw [(hDegrees y hy).1 hB]
        decide
      · rw [(hDegrees y hy).2 hB]
        decide
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hPos
    exact ⟨i, (mem_actualIncident cells y i).mp hi⟩
  have hEndpointClosed {i : Fin k} {y : X}
      (hy : y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i)) :
      y ∈ closedArc (cells i) := by
    rcases hy with rfl | rfl
    · exact left_in_closedArc (cells i)
    · exact right_in_closedArc (cells i)
  have hEnds (i : Fin k) (y : X) (hc : y ∈ closedArc (cells i))
      (ho : y ∉ openArc (cells i)) :
      y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i) := by
    have h := (hTop i).2.2.2.1
    rw [(hTop i).2.2.1] at h
    have hy : y ∈ ({leftEndpoint (cells i), rightEndpoint (cells i)} : Set X) :=
      h ▸ (show y ∈ closedArc (cells i) \ openArc (cells i) from ⟨hc, ho⟩)
    simpa using hy
  have hEndAtVertex (i : Fin k) (y : X) (hy : y ∈ V) (hc : y ∈ closedArc (cells i)) :
      y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i) :=
    hEnds i y hc (fun ho => Set.disjoint_left.mp (hCells i).1.2.2 ho hy)
  have hOpenOffVertex (i : Fin k) (y : X) (hy : y ∉ V) (hc : y ∈ closedArc (cells i)) :
      y ∈ openArc (cells i) := by
    by_contra ho
    rcases hEnds i y hc ho with he | he
    · exact hy (he.symm ▸ (hCells i).1.1)
    · exact hy (he.symm ▸ (hCells i).1.2.1)
  have hCover (y : X) : ∃ i, y ∈ closedArc (cells i) := by
    by_cases hy : y ∈ V
    · obtain ⟨i, hi⟩ := hEveryVertex y hy
      exact ⟨i, hEndpointClosed hi⟩
    · have hyUnion : y ∈ ⋃ i, openArc (cells i) := hUnion.symm ▸ hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyUnion
      exact ⟨i, openArc_subset_closedArc (cells i) hi⟩
  have hVertexEq : chosenRegion cells x ∩ (V : Set X) = (chosenVertices V cells x : Set X) := by
    ext y
    constructor
    · rintro ⟨hRegion, hy⟩
      obtain ⟨i, hi, hc⟩ := (mem_chosenRegion_iff cells x y).mp hRegion
      exact (mem_chosenVertex V cells x y).mpr ⟨hy,
        (chosen_iff_reachable_at_endpoint cells x y i (hEndAtVertex i y hy hc)).mp hi⟩
    · intro h
      obtain ⟨hy, hReach⟩ := (mem_chosenVertex V cells x y).mp h
      obtain ⟨i, hEnd⟩ := hEveryVertex y hy
      have hChoose := (chosen_iff_reachable_at_endpoint cells x y i hEnd).mpr hReach
      exact ⟨(mem_chosenRegion_iff cells x y).mpr ⟨i, hChoose, hEndpointClosed hEnd⟩, hy⟩
  have hOtherEq : chosenRegion cells x = (otherRegion cells x)ᶜ := by
    ext y
    constructor
    · intro hRegion hOther
      obtain ⟨i, hi, hc⟩ := (mem_chosenRegion_iff cells x y).mp hRegion
      obtain ⟨j, hj, hd⟩ := (mem_otherRegion_iff cells x y).mp hOther
      by_cases hy : y ∈ V
      · have hReach := (chosen_iff_reachable_at_endpoint cells x y i (hEndAtVertex i y hy hc)).mp hi
        exact hj ((chosen_iff_reachable_at_endpoint cells x y j (hEndAtVertex j y hy hd)).mpr hReach)
      · have hNe : i ≠ j := fun h => hj (h ▸ hi)
        exact Set.disjoint_left.mp (hDisjoint i j hNe) (hOpenOffVertex i y hy hc) (hOpenOffVertex j y hy hd)
    · intro hOther
      obtain ⟨i, hi⟩ := hCover y
      by_cases hChoose : i ∈ chosenCells cells x
      · exact (mem_chosenRegion_iff cells x y).mpr ⟨i, hChoose, hi⟩
      · exact (hOther ((mem_otherRegion_iff cells x y).mpr ⟨i, hChoose, hi⟩)).elim
  refine ⟨hVertexEq, ?_, hOtherEq, ?_⟩
  · ext y
    constructor
    · intro hy
      by_cases hv : y ∈ V
      · exact Or.inl (hVertexEq ▸ ⟨hy, hv⟩)
      · obtain ⟨i, hi, hc⟩ := (mem_chosenRegion_iff cells x y).mp hy
        exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hOpenOffVertex i y hv hc⟩⟩)
    · rintro (hy | hy)
      · exact (show y ∈ chosenRegion cells x ∩ (V : Set X) from hVertexEq.symm ▸ hy).1
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
        obtain ⟨hc, ho⟩ := mem_iUnion.mp hi
        exact (mem_chosenRegion_iff cells x y).mpr ⟨i, hc, openArc_subset_closedArc (cells i) ho⟩
  · refine ⟨(compact_closed_arc_union cells (chosenCells cells x : Set (Fin k))).isClosed, ?_⟩
    rw [hOtherEq]
    exact (compact_closed_arc_union cells (chosenCells cells x : Set (Fin k))ᶜ).isClosed.isOpen_compl

private theorem closedArc_connected {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart) :
    IsConnected (closedArc a) :=
  (isConnected_Icc a.proper.le).image (chart a.anchor).symm
    ((chart a.anchor).continuousOn_symm.mono a.inside)

private theorem reachable_mem_component {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (cells : Fin k → ClosedChartArc chart) (x y : X)
    (h : Relation.ReflTransGen (joinsByCell cells) x y) : y ∈ connectedComponent x := by
  induction h with
  | refl => exact mem_connectedComponent
  | @tail r s _ hStep ih =>
    rw [connectedComponent_eq ih]
    obtain ⟨i, ⟨hr, hs⟩ | ⟨hr, hs⟩⟩ := hStep
    · rw [hr, hs]
      exact (closedArc_connected (cells i)).subset_connectedComponent
        (left_in_closedArc (cells i)) (right_in_closedArc (cells i))
    · rw [hr, hs]
      exact (closedArc_connected (cells i)).subset_connectedComponent
        (right_in_closedArc (cells i)) (left_in_closedArc (cells i))

theorem the_same_actual_cell_region_is_the_original_connected_component :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x : X),
      actualAtlas B chart → finiteSubdivision B arcs V cells → x ∈ V →
      IsConnected (chosenRegion cells x) ∧
      IsCompact (chosenRegion cells x) ∧ chosenRegion cells x = connectedComponent x := by
  intro X _ _ chart B n k arcs V cells x hAtlas hSub hx
  obtain ⟨hVertices, _, _, hClopen⟩ :=
    the_same_chosen_cells_give_the_actual_clopen_region X chart B n k arcs V cells x hAtlas hSub hx
  have hxChosen : x ∈ chosenVertices V cells x :=
    (mem_chosenVertex V cells x x).mpr ⟨hx, Relation.ReflTransGen.refl⟩
  have hxRegion : x ∈ chosenRegion cells x :=
    (show x ∈ chosenRegion cells x ∩ (V : Set X) from hVertices.symm ▸ hxChosen).1
  have hSubReg : chosenRegion cells x ⊆ connectedComponent x := by
    intro y hy
    obtain ⟨i, hi, hc⟩ := (mem_chosenRegion_iff cells x y).mp hy
    have hReach := reachable_mem_component cells x _ ((mem_chosenCell cells x i).mp hi)
    rw [connectedComponent_eq hReach]
    exact (closedArc_connected (cells i)).subset_connectedComponent (left_in_closedArc (cells i)) hc
  have hEq := hSubReg.antisymm (hClopen.connectedComponent_subset hxRegion)
  exact ⟨hEq.symm ▸ isConnected_connectedComponent,
    compact_closed_arc_union cells (chosenCells cells x : Set (Fin k)), hEq⟩


theorem the_same_component_cells_give_their_exact_incidence_sum :
    ∀ (X : Type u) [TopologicalSpace X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x : X),
      finiteSubdivision B arcs V cells → x ∈ V →
      (∀ y ∈ chosenVertices V cells x, incident cells y ⊆ chosenCells cells x) ∧
      (∑ y ∈ chosenVertices V cells x, (incident cells y).card) = 2 * (chosenCells cells x).card := by
  classical
  intro X _ chart B n k arcs V cells x hSub _hx
  let W := chosenVertices V cells x
  let C := chosenCells cells x
  obtain ⟨_, _, _, hCells, hTop, _, _⟩ := hSub
  have hIncluded (y : X) (hy : y ∈ W) : incident cells y ⊆ C := by
    intro i hi
    exact (chosen_iff_reachable_at_endpoint cells x y i ((mem_actualIncident cells y i).mp hi)).mpr
      ((mem_chosenVertex V cells x y).mp hy).2
  refine ⟨hIncluded, ?_⟩
  let P (i : Fin k) (y : X) := y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i)
  have hAtVertex (y : X) (hy : y ∈ W) :
      (incident cells y).card = ∑ i ∈ C, if P i y then 1 else 0 := by
    rw [Finset.sum_boole]
    have hEq : incident cells y = C.filter (fun i => P i y) := by
      ext i
      rw [Finset.mem_filter]
      exact ⟨fun hi => ⟨hIncluded y hy hi, (mem_actualIncident cells y i).mp hi⟩,
        fun hi => (mem_actualIncident cells y i).mpr hi.2⟩
    rw [hEq]
    norm_num
  have hAtCell (i : Fin k) (hi : i ∈ C) : (∑ y ∈ W, if P i y then 1 else 0) = 2 := by
    have hlo : leftEndpoint (cells i) ∈ W := (mem_chosenVertex V cells x _).mpr
      ⟨(hCells i).1.1, (mem_chosenCell cells x i).mp hi⟩
    have hhi : rightEndpoint (cells i) ∈ W := (mem_chosenVertex V cells x _).mpr
      ⟨(hCells i).1.2.1, (the_same_actual_cell_has_its_reachable_two_endpoints X chart k cells x i).1.mp hi⟩
    have hEq : W.filter (fun y => P i y) = {leftEndpoint (cells i), rightEndpoint (cells i)} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P]
      constructor
      · exact And.right
      · rintro (rfl | rfl)
        · exact ⟨hlo, Or.inl rfl⟩
        · exact ⟨hhi, Or.inr rfl⟩
    rw [Finset.sum_boole, hEq, Finset.card_insert_of_notMem (by
      simpa only [Finset.mem_singleton] using (hTop i).2.2.2.2), Finset.card_singleton]
    norm_num
  change (∑ y ∈ W, (incident cells y).card) = 2 * C.card
  calc
    (∑ y ∈ W, (incident cells y).card) = ∑ y ∈ W, ∑ i ∈ C, if P i y then 1 else 0 :=
      Finset.sum_congr rfl hAtVertex
    _ = ∑ i ∈ C, ∑ y ∈ W, if P i y then 1 else 0 := Finset.sum_comm
    _ = ∑ _i ∈ C, (2 : ℕ) := Finset.sum_congr rfl hAtCell
    _ = 2 * C.card := by simp [Nat.mul_comm]

theorem the_same_component_boundary_is_finite_and_even :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x : X),
      actualAtlas B chart → finiteSubdivision B arcs V cells → x ∈ V →
      (boundaryVertices B (chosenVertices V cells x) : Set X) = B ∩ connectedComponent x ∧
      Even (boundaryVertices B (chosenVertices V cells x)).card := by
  classical
  intro X _ _ chart B n k arcs V cells x hAtlas hSub hx
  let W := chosenVertices V cells x
  have hCC := (the_same_actual_cell_region_is_the_original_connected_component
    X chart B n k arcs V cells x hAtlas hSub hx).2.2
  have hVert := (the_same_chosen_cells_give_the_actual_clopen_region
    X chart B n k arcs V cells x hAtlas hSub hx).1
  have hB : B ⊆ (V : Set X) := hSub.2.2.1
  have hDegrees := the_actual_vertices_have_their_one_or_two_incident_cells X chart B n k arcs V cells hAtlas hSub
  constructor
  · ext y
    simp only [Finset.mem_coe, boundaryVertices, Finset.mem_filter, mem_inter_iff]
    constructor
    · rintro ⟨hW, hy⟩
      have hw : y ∈ (W : Set X) := hW
      rw [← hVert, hCC] at hw
      exact ⟨hy, hw.1⟩
    · rintro ⟨hy, hc⟩
      have hw : y ∈ (W : Set X) := by
        rw [← hVert, hCC]
        exact ⟨hc, hB hy⟩
      exact ⟨hw, hy⟩
  · let degree (y : X) := (incident cells y).card
    let I := W.filter (fun y => y ∉ B)
    have hMem (y : X) (hy : y ∈ W) : y ∈ V := ((mem_chosenVertex V cells x y).mp hy).1
    have hBSum : (∑ y ∈ boundaryVertices B W, degree y) = (boundaryVertices B W).card := by
      calc
        _ = ∑ _y ∈ boundaryVertices B W, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro y hy
          have h := Finset.mem_filter.mp (show y ∈ W.filter (fun z => z ∈ B) from hy)
          exact (hDegrees y (hMem y h.1)).1 h.2
        _ = _ := by simp
    have hISum : (∑ y ∈ I, degree y) = I.card * 2 := by
      calc
        _ = ∑ _y ∈ I, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro y hy
          have h := Finset.mem_filter.mp (show y ∈ W.filter (fun z => z ∉ B) from hy)
          exact (hDegrees y (hMem y h.1)).2 h.2
        _ = _ := by simp [Nat.mul_comm]
    have hSplit := Finset.sum_filter_add_sum_filter_not W (fun y => y ∈ B) degree
    change (∑ y ∈ boundaryVertices B W, degree y) + (∑ y ∈ I, degree y) =
      ∑ y ∈ W, degree y at hSplit
    have hSum := (the_same_component_cells_give_their_exact_incidence_sum X chart B n k arcs V cells x hSub hx).2
    have hEven : Even ((boundaryVertices B W).card + I.card * 2) := by
      rw [← hBSum, ← hISum, hSplit]
      change Even (∑ y ∈ chosenVertices V cells x, (incident cells y).card)
      rw [hSum]
      exact ⟨_, two_mul _⟩
    exact (Nat.even_add.mp hEven).2 ⟨I.card, by omega⟩

theorem the_same_boundary_component_has_its_actual_second_boundary :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x : X),
      actualAtlas B chart → finiteSubdivision B arcs V cells → x ∈ B →
      IsOpen (connectedComponent x) ∧ ∃ y ∈ B, y ≠ x ∧ y ∈ connectedComponent x := by
  classical
  intro X _ _ chart B n k arcs V cells x hAtlas hSub hx
  have hxV : x ∈ V := hSub.2.2.1 hx
  have hCC := (the_same_actual_cell_region_is_the_original_connected_component
    X chart B n k arcs V cells x hAtlas hSub hxV).2.2
  have hClopen := (the_same_chosen_cells_give_the_actual_clopen_region
    X chart B n k arcs V cells x hAtlas hSub hxV).2.2.2
  obtain ⟨hFinite, hEven⟩ :=
    the_same_component_boundary_is_finite_and_even X chart B n k arcs V cells x hAtlas hSub hxV
  let S := boundaryVertices B (chosenVertices V cells x)
  have hxS : x ∈ S := by
    change x ∈ (S : Set X)
    rw [hFinite]
    exact ⟨hx, mem_connectedComponent⟩
  have hOther : ∃ y ∈ S, y ≠ x := by
    by_contra hNo
    have hSingleton : S = {x} := by
      ext y
      rw [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hNe
        exact hNo ⟨y, hy, hNe⟩
      · rintro rfl
        exact hxS
    change Even S.card at hEven
    rw [hSingleton, Finset.card_singleton] at hEven
    exact (by decide : ¬ Even 1) hEven
  obtain ⟨y, hy, hNe⟩ := hOther
  have hyBC : y ∈ B ∩ connectedComponent x := hFinite ▸ (show y ∈ (S : Set X) from hy)
  exact ⟨hCC ▸ hClopen.2, y, hyBC.1, hNe, hyBC.2⟩


theorem the_same_reducer_component_contains_its_actual_broken_pair :
    ∀ (M : Type w) (P : Type z) [TopologicalSpace (M ⊕ P)] [CompactSpace (M ⊕ P)] [T2Space (M ⊕ P)]
      (z₀ : M) (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal)
      (reducer : OpenPartialHomeomorph (M ⊕ P) NNReal)
      (ordinary : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal),
      exactAtlas z₀ e reducer ordinary →
      Finite P ∧ Odd (Nat.card P) ∧
      IsOpen (connectedComponent (Sum.inl z₀ : M ⊕ P)) ∧
      ∃ p : P, Sum.inr p ∈ connectedComponent (Sum.inl z₀ : M ⊕ P) ∧
        Sum.inr p ∈ (e p).source ∧ e p (Sum.inr p) = 0 := by
  classical
  intro M P _ _ _ z₀ e reducer ordinary hExact
  obtain ⟨hFinite, hOdd⟩ :=
    the_same_original_broken_boundary_is_finite_and_odd M P z₀ e reducer ordinary hExact
  obtain ⟨chart, hReducer, hBroken, hOrdinary, n, arcs, V, k, cells, hSub⟩ :=
    the_same_original_compactification_has_its_finite_arc_subdivision M P z₀ e reducer ordinary hExact
  let B := distinguishedBoundary (P := P) z₀
  obtain ⟨hRSource, _, hOrdSource, hESource, hRZero, hOrdZero, hEZero⟩ := hExact
  have hAtlas : actualAtlas B chart := by
    intro x
    cases x with
    | inl m =>
      by_cases hm : m = z₀
      · subst m
        rw [hReducer]
        exact ⟨hRSource, hRZero⟩
      · rw [hOrdinary m hm]
        exact ⟨hOrdSource ⟨m, hm⟩, hOrdZero ⟨m, hm⟩⟩
    | inr p =>
      rw [hBroken p]
      exact ⟨hESource p, hEZero p⟩
  have hz₀ : (Sum.inl z₀ : M ⊕ P) ∈ B := Or.inl (mem_singleton _)
  obtain ⟨hOpen, y, hy, hNe, hyComponent⟩ :=
    the_same_boundary_component_has_its_actual_second_boundary (M ⊕ P) chart B n k arcs V cells
      (Sum.inl z₀) hAtlas hSub hz₀
  refine ⟨hFinite, hOdd, hOpen, ?_⟩
  change y ∈ ({Sum.inl z₀} ∪ Set.range Sum.inr : Set (M ⊕ P)) at hy
  rcases hy with hyReducer | ⟨p, rfl⟩
  · exact (hNe (mem_singleton_iff.mp hyReducer)).elim
  · exact ⟨p, hyComponent, hESource p,
      (hEZero p (Sum.inr p) (hESource p)).mpr (Or.inr (Set.mem_range_self p))⟩

theorem the_same_reducer_component_recovers_its_actual_ranked_broken_tail :
    ∀ (X : Type u) (M : Type w) (P : Type z) [TopologicalSpace M] [TopologicalSpace (M ⊕ P)]
      [CompactSpace (M ⊕ P)] [T2Space (M ⊕ P)]
      (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
      (high : P → ℕ → X → ℝ) (length : P → X → ℝ) (γ : P → ℝ → M) (a : P → ℝ → X)
      (T₀ : P → ℝ) (c : ℝ) (z₀ : M)
      (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal)
      (reducer : OpenPartialHomeomorph (M ⊕ P) NNReal)
      (ordinary : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal),
      exactAtlas z₀ e reducer ordinary → exactCollars T₀ γ c e →
      actualRankedBasis (ranked q label middle high length) →
      forwardProfiles q label middle high length γ a →
      ∃ p : P,
        Sum.inr p ∈ connectedComponent (Sum.inl z₀ : M ⊕ P) ∧ e p (Sum.inr p) = 0 ∧
        Tendsto (fun t : ℝ => (Sum.inl (γ p t) : M ⊕ P)) atTop (𝓝 (Sum.inr p)) ∧
        (∀ n, ∀ᶠ t in atTop, γ p t ∈ ranked q label middle high length p n) ∧
        (∀ᶠ t in atTop, q (a p t) = γ p t ∧ T₀ p < t ∧
          Sum.inl (γ p t) ∈ connectedComponent (Sum.inl z₀ : M ⊕ P) ∧
          e p (Sum.inl (γ p t)) = originalCollarCoordinate c t) ∧
        Tendsto (fun t => middle p (a p t)) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun t => high p i (a p t)) atTop (𝓝 0)) ∧
        Tendsto (fun t => length p (a p t)) atTop atTop := by
  intro X M P _ _ _ _ q label middle high length γ a T₀ c z₀ e reducer ordinary
    hAtlas hCollars hBasis hForward
  obtain ⟨_, _, hOpen, p, hpComponent, _, hpZero⟩ :=
    the_same_reducer_component_contains_its_actual_broken_pair M P z₀ e reducer ordinary hAtlas
  have hGenerated :=
    the_same_forward_physical_profiles_enter_the_actual_ranked_windows X M P q label middle high length
      γ a hForward p
  have hRanks (n : ℕ) : ∀ᶠ t in atTop, γ p t ∈ ranked q label middle high length p n :=
    hGenerated.eventually (Filter.mem_generate_of_mem (Set.mem_range_self n))
  have hTendsto : Tendsto (fun t : ℝ => (Sum.inl (γ p t) : M ⊕ P)) atTop (𝓝 (Sum.inr p)) := by
    refine Filter.tendsto_def.2 ?_
    intro S hS
    obtain ⟨O, hOS, hO, hpO⟩ := mem_nhds_iff.mp hS
    obtain ⟨n, hn⟩ := ((hBasis.1 O).mp hO).2 p hpO
    exact (hRanks n).mono fun _ ht => hOS (hn ht)
  have hEventuallyComponent :
      ∀ᶠ t in atTop, Sum.inl (γ p t) ∈ connectedComponent (Sum.inl z₀ : M ⊕ P) :=
    hTendsto.eventually (hOpen.mem_nhds hpComponent)
  have hTail : ∀ᶠ t in atTop, q (a p t) = γ p t ∧ T₀ p < t ∧
      Sum.inl (γ p t) ∈ connectedComponent (Sum.inl z₀ : M ⊕ P) ∧
      e p (Sum.inl (γ p t)) = originalCollarCoordinate c t := by
    filter_upwards [hForward.1 p, Ioi_mem_atTop (T₀ p), hEventuallyComponent] with t htQ htT htC
    exact ⟨htQ, htT, htC, (hCollars p).2.2.2 t htT⟩
  exact ⟨p, hpComponent, hpZero, hTendsto, hRanks, hTail,
    hForward.2.2.1 p, hForward.2.2.2.1 p, hForward.2.2.2.2 p⟩


end KnotHolonomy.ProofExecution20261113.OriginalCompactifiedReducerFindsItsActualBrokenTail
