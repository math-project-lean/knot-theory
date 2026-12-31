import KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary

noncomputable section
open Set
open scoped _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision

universe u w z

open OriginalASDRankedCompactificationHasItsExactBoundary (exactAtlas distinguishedBoundary)

def actualAtlas {X : Type u} [TopologicalSpace X] (B : Set X)
    (chart : X → OpenPartialHomeomorph X NNReal) : Prop :=
  ∀ x, x ∈ (chart x).source ∧ ∀ y ∈ (chart x).source, chart x y = 0 ↔ y ∈ B

structure ClosedChartArc {X : Type u} [TopologicalSpace X]
    (chart : X → OpenPartialHomeomorph X NNReal) where
  anchor : X
  lower : NNReal
  upper : NNReal
  proper : lower < upper
  inside : Icc lower upper ⊆ (chart anchor).target

def leftEndpoint {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    (a : ClosedChartArc chart) : X := (chart a.anchor).symm a.lower

def rightEndpoint {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    (a : ClosedChartArc chart) : X := (chart a.anchor).symm a.upper

def openArc {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    (a : ClosedChartArc chart) : Set X := (chart a.anchor).symm '' Ioo a.lower a.upper

def closedArc {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    (a : ClosedChartArc chart) : Set X := (chart a.anchor).symm '' Icc a.lower a.upper

def insideOriginalArc {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    (b a : ClosedChartArc chart) : Prop :=
  b.anchor = a.anchor ∧ a.lower ≤ b.lower ∧ b.upper ≤ a.upper

def arcVertices {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    {n : ℕ} (arcs : Fin n → ClosedChartArc chart) : Set X :=
  {x | ∃ i, x = leftEndpoint (arcs i) ∨ x = rightEndpoint (arcs i)}

def isCell {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    (V : Finset X) (a : ClosedChartArc chart) : Prop :=
  leftEndpoint a ∈ V ∧ rightEndpoint a ∈ V ∧ Disjoint (openArc a) (V : Set X)

def finiteSubdivision {X : Type u} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    (B : Set X) {n m : ℕ} (arcs : Fin n → ClosedChartArc chart) (V : Finset X)
    (cells : Fin m → ClosedChartArc chart) : Prop :=
  (∀ x : X, ∃ i, x ∈ interior (closedArc (arcs i))) ∧
  (V : Set X) = arcVertices arcs ∧ B ⊆ (V : Set X) ∧
  (∀ j, isCell V (cells j) ∧ ∃ i, insideOriginalArc (cells j) (arcs i)) ∧
  (∀ j, IsOpen (openArc (cells j)) ∧ IsConnected (openArc (cells j)) ∧
    closure (openArc (cells j)) = closedArc (cells j) ∧
    closure (openArc (cells j)) \ openArc (cells j) =
      {leftEndpoint (cells j), rightEndpoint (cells j)} ∧
    leftEndpoint (cells j) ≠ rightEndpoint (cells j)) ∧
  (∀ j k, j ≠ k → Disjoint (openArc (cells j)) (openArc (cells k))) ∧
  (⋃ j, openArc (cells j)) = (V : Set X)ᶜ


private theorem closedIntervalNeighborhood
    (U : Set NNReal) (t : NNReal) (hU : U ∈ 𝓝 t) :
    ∃ lo hi : NNReal, lo < hi ∧ Icc lo hi ⊆ U ∧ Icc lo hi ∈ 𝓝 t := by
  by_cases hzero : t = 0
  · subst t
    obtain ⟨b, hb, hUb⟩ :=
      mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hU)
    refine ⟨0, b, hb, hUb, Filter.mem_of_superset (Iio_mem_nhds hb) ?_⟩
    intro y hy
    exact ⟨zero_le, hy.le⟩
  · have ht : 0 < t := lt_of_le_of_ne zero_le (Ne.symm hzero)
    obtain ⟨l, r, ⟨hlt, htr⟩, hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht⟩ (exists_gt t)).mp hU
    obtain ⟨a, hla, hat⟩ := exists_between hlt
    obtain ⟨b, htb, hbr⟩ := exists_between htr
    refine ⟨a, b, hat.trans htb, ?_, Filter.mem_of_superset (Ioo_mem_nhds hat htb) Ioo_subset_Icc_self⟩
    intro y hy
    exact hsub ⟨hla.trans_le hy.1, hy.2.trans_lt hbr⟩

private theorem closedArc_coordinates {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart) (x : X) :
    x ∈ closedArc a ↔ x ∈ (chart a.anchor).source ∧ chart a.anchor x ∈ Icc a.lower a.upper := by
  rw [closedArc, (chart a.anchor).symm_image_eq_source_inter_preimage a.inside]
  rfl

private theorem openArc_coordinates {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart) (x : X) :
    x ∈ openArc a ↔ x ∈ (chart a.anchor).source ∧ chart a.anchor x ∈ Ioo a.lower a.upper := by
  rw [openArc, (chart a.anchor).symm_image_eq_source_inter_preimage
    (Ioo_subset_Icc_self.trans a.inside)]
  rfl

theorem the_same_actual_chart_contains_a_closed_arc_neighborhood :
    ∀ (X : Type u) [TopologicalSpace X] (B : Set X) (chart : X → OpenPartialHomeomorph X NNReal),
      actualAtlas B chart → ∀ x : X, ∃ a : ClosedChartArc chart, a.anchor = x ∧
        x ∈ interior (closedArc a) := by
  intro X _ B chart hAtlas x
  let e := chart x
  have hx : x ∈ e.source := (hAtlas x).1
  obtain ⟨lo, hi, hlt, hsub, hnhds⟩ := closedIntervalNeighborhood e.target (e x)
    (e.open_target.mem_nhds (e.map_source hx))
  let a : ClosedChartArc chart := ⟨x, lo, hi, hlt, hsub⟩
  refine ⟨a, rfl, mem_interior_iff_mem_nhds.mpr ?_⟩
  change e.symm '' Icc lo hi ∈ 𝓝 x
  rw [e.symm_image_eq_source_inter_preimage hsub]
  exact Filter.inter_mem (e.open_source.mem_nhds hx) ((e.continuousAt hx).preimage_mem_nhds hnhds)

theorem the_actual_closed_chart_arc_has_its_open_cell_and_endpoints :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (a : ClosedChartArc chart),
      IsCompact (closedArc a) ∧ IsOpen (openArc a) ∧ IsConnected (openArc a) ∧
        closure (openArc a) = closedArc a ∧
        closedArc a \ openArc a = {leftEndpoint a, rightEndpoint a} ∧ leftEndpoint a ≠ rightEndpoint a := by
  intro X _ _ chart a
  let e := chart a.anchor
  have hc : ContinuousOn e.symm (Icc a.lower a.upper) := e.continuousOn_symm.mono a.inside
  have hcpt : IsCompact (closedArc a) := isCompact_Icc.image_of_continuousOn hc
  have ho : Ioo a.lower a.upper ⊆ e.target := Ioo_subset_Icc_self.trans a.inside
  have hlo : a.lower ∈ e.target := a.inside ⟨le_rfl, a.proper.le⟩
  have hhi : a.upper ∈ e.target := a.inside ⟨a.proper.le, le_rfl⟩
  refine ⟨hcpt, e.isOpen_image_symm_of_subset_target isOpen_Ioo ho,
    (isConnected_Ioo a.proper).image e.symm (e.continuousOn_symm.mono ho), ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · exact closure_minimal (image_mono Ioo_subset_Icc_self) hcpt.isClosed
    · have hinterval : closure (Ioo a.lower a.upper) = Icc a.lower a.upper := closure_Ioo a.proper.ne
      have hcont : ContinuousOn e.symm (closure (Ioo a.lower a.upper)) := hinterval ▸ hc
      simpa only [hinterval, closedArc, openArc] using hcont.image_closure
  · ext x
    constructor
    · rintro ⟨hx, hxo⟩
      obtain ⟨hxs, hcoord⟩ := (closedArc_coordinates a x).mp hx
      rcases eq_or_lt_of_le hcoord.1 with hleft | hleft
      · have hxend : x = leftEndpoint a := by
          change x = e.symm a.lower
          rw [hleft, e.left_inv hxs]
        exact Or.inl hxend
      · rcases eq_or_lt_of_le hcoord.2 with hright | hright
        · have hxend : x = rightEndpoint a := by
            change x = e.symm a.upper
            rw [← hright, e.left_inv hxs]
          exact Or.inr (mem_singleton_iff.mpr hxend)
        · exact (hxo ((openArc_coordinates a x).mpr ⟨hxs, hleft, hright⟩)).elim
    · intro hx
      rcases (show x = leftEndpoint a ∨ x = rightEndpoint a from by simpa using hx) with h | h
      · subst x
        refine ⟨⟨a.lower, ⟨le_rfl, a.proper.le⟩, rfl⟩, ?_⟩
        intro h
        have hcoord := ((openArc_coordinates a (leftEndpoint a)).mp h).2.1
        change a.lower < e (e.symm a.lower) at hcoord
        rw [e.right_inv hlo] at hcoord
        exact (lt_irrefl _ hcoord)
      · subst x
        refine ⟨⟨a.upper, ⟨a.proper.le, le_rfl⟩, rfl⟩, ?_⟩
        intro h
        have hcoord := ((openArc_coordinates a (rightEndpoint a)).mp h).2.2
        change e (e.symm a.upper) < a.upper at hcoord
        rw [e.right_inv hhi] at hcoord
        exact (lt_irrefl _ hcoord)
  · exact fun heq => a.proper.ne (e.symm.injOn hlo hhi heq)

theorem the_same_compact_space_has_its_finite_closed_arc_cover :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] (B : Set X)
      (chart : X → OpenPartialHomeomorph X NNReal), actualAtlas B chart →
      ∃ (n : ℕ) (arcs : Fin n → ClosedChartArc chart) (V : Finset X),
        (∀ x : X, ∃ i, x ∈ interior (closedArc (arcs i))) ∧
        (V : Set X) = arcVertices arcs ∧ B ⊆ (V : Set X) := by
  classical
  intro X _ _ B chart hAtlas
  choose a haAnchor haInterior using the_same_actual_chart_contains_a_closed_arc_neighborhood X B chart hAtlas
  obtain ⟨picked, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => interior (closedArc (a x))) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, haInterior x⟩)
  let index := picked.equivFin
  let arcs : Fin picked.card → ClosedChartArc chart := fun i => a (index.symm i).val
  let V : Finset X := (Finset.univ.image (fun i => leftEndpoint (arcs i))) ∪
    (Finset.univ.image (fun i => rightEndpoint (arcs i)))
  have hCover (x : X) : ∃ i, x ∈ interior (closedArc (arcs i)) := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨hkp, hkx⟩ := mem_iUnion.mp hk
    exact ⟨index ⟨k, hkp⟩, by simpa only [arcs, Equiv.symm_apply_apply] using hkx⟩
  have hVertices : (V : Set X) = arcVertices arcs := by
    ext x
    simp only [V, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      arcVertices, mem_ofPred_eq]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  refine ⟨picked.card, arcs, V, hCover, hVertices, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hCover x
  let arc := arcs i
  obtain ⟨hSource, hCoord⟩ := (closedArc_coordinates arc x).mp (interior_subset hi)
  have hZero := ((hAtlas arc.anchor).2 x hSource).mpr hx
  have hLower : arc.lower = 0 :=
    le_antisymm (hZero ▸ hCoord.1) zero_le
  have hEndpoint : x = leftEndpoint arc := by
    change x = (chart arc.anchor).symm arc.lower
    rw [hLower, ← hZero, (chart arc.anchor).left_inv hSource]
  rw [hVertices]
  exact ⟨i, Or.inl hEndpoint⟩



private noncomputable def vertexCoordinates {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (V : Finset X) (a : ClosedChartArc chart) :
    Finset NNReal := by
  classical
  exact (V.filter (fun x => x ∈ closedArc a)).image (chart a.anchor)

private theorem mem_vertexCoordinates {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} (V : Finset X) (a : ClosedChartArc chart)
    (t : NNReal) :
    t ∈ vertexCoordinates V a ↔ t ∈ Icc a.lower a.upper ∧ (chart a.anchor).symm t ∈ V := by
  classical
  let e := chart a.anchor
  change t ∈ (V.filter (fun x => x ∈ closedArc a)).image e ↔
    t ∈ Icc a.lower a.upper ∧ e.symm t ∈ V
  constructor
  · intro ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hxV, hxA⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxS, hxI⟩ := (closedArc_coordinates a x).mp hxA
    exact ⟨hxI, by simpa only [e.left_inv hxS] using hxV⟩
  · rintro ⟨htI, htV⟩
    exact Finset.mem_image.mpr ⟨e.symm t, Finset.mem_filter.mpr ⟨htV, ⟨t, htI, rfl⟩⟩,
      e.right_inv (a.inside htI)⟩

private theorem precedingFollowingCoordinates
    (S : Finset NNReal) (l r t : NNReal) (hl : l ∈ S) (hr : r ∈ S)
    (hlt : l < t) (htr : t < r) (ht : t ∉ S) :
    ∃ lo ∈ S, ∃ hi ∈ S, lo < t ∧ t < hi ∧ ∀ s ∈ S, s ∉ Ioo lo hi := by
  let below := S.filter (fun s => s < t)
  let above := S.filter (fun s => t < s)
  have hbelow : below.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hl, hlt⟩⟩
  have habove : above.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, htr⟩⟩
  let lo := below.max' hbelow
  let hi := above.min' habove
  have hlo : lo ∈ S ∧ lo < t := Finset.mem_filter.mp (below.max'_mem _)
  have hhi : hi ∈ S ∧ t < hi := Finset.mem_filter.mp (above.min'_mem _)
  refine ⟨lo, hlo.1, hi, hhi.1, hlo.2, hhi.2, ?_⟩
  intro s hs hbetween
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hmem : s ∈ below := Finset.mem_filter.mpr ⟨hs, hst⟩
    exact (not_le_of_gt hbetween.1) (below.le_max' s hmem)
  · exact ht hs
  · have hmem : s ∈ above := Finset.mem_filter.mpr ⟨hs, hts⟩
    exact (not_le_of_gt hbetween.2) (above.min'_le s hmem)

theorem the_actual_preceding_and_following_vertices_cut_the_same_arc :
    ∀ (X : Type u) [TopologicalSpace X] (chart : X → OpenPartialHomeomorph X NNReal)
      (V : Finset X) (a : ClosedChartArc chart),
      leftEndpoint a ∈ V → rightEndpoint a ∈ V →
      ∀ x ∈ closedArc a \ (V : Set X), ∃ b : ClosedChartArc chart,
        insideOriginalArc b a ∧ isCell V b ∧ x ∈ openArc b := by
  intro X _ chart V a hLeft hRight x hx
  let e := chart a.anchor
  let S := vertexCoordinates V a
  obtain ⟨hxS, hxI⟩ := (closedArc_coordinates a x).mp hx.1
  have hLeftS : a.lower ∈ S := (mem_vertexCoordinates V a a.lower).mpr
    ⟨⟨le_rfl, a.proper.le⟩, hLeft⟩
  have hRightS : a.upper ∈ S := (mem_vertexCoordinates V a a.upper).mpr
    ⟨⟨a.proper.le, le_rfl⟩, hRight⟩
  have ht : e x ∉ S := by
    intro h
    have hV := ((mem_vertexCoordinates V a (e x)).mp h).2
    change e.symm (e x) ∈ V at hV
    rw [e.left_inv hxS] at hV
    exact hx.2 hV
  have hlt : a.lower < e x := lt_of_le_of_ne hxI.1 (fun h => ht (h ▸ hLeftS))
  have htr : e x < a.upper := lt_of_le_of_ne hxI.2 (fun h => ht (h.symm ▸ hRightS))
  obtain ⟨lo, hlo, hi, hhi, hlt', htr', hbetween⟩ :=
    precedingFollowingCoordinates S a.lower a.upper (e x) hLeftS hRightS hlt htr ht
  obtain ⟨hloI, hloV⟩ := (mem_vertexCoordinates V a lo).mp hlo
  obtain ⟨hhiI, hhiV⟩ := (mem_vertexCoordinates V a hi).mp hhi
  let b : ClosedChartArc chart :=
    ⟨a.anchor, lo, hi, hlt'.trans htr', (Icc_subset_Icc hloI.1 hhiI.2).trans a.inside⟩
  refine ⟨b, ⟨rfl, hloI.1, hhiI.2⟩, ⟨hloV, hhiV, ?_⟩,
    (openArc_coordinates b x).mpr ⟨hxS, hlt', htr'⟩⟩
  refine Set.disjoint_left.mpr ?_
  intro y hy hyV
  obtain ⟨hyS, hyI⟩ := (openArc_coordinates b y).mp hy
  have hyCoord : e y ∈ S := (mem_vertexCoordinates V a (e y)).mpr
    ⟨⟨hloI.1.trans hyI.1.le, hyI.2.le.trans hhiI.2⟩,
      by
        change e.symm (e y) ∈ V
        rw [e.left_inv hyS]
        exact hyV⟩
  exact hbetween (e y) hyCoord hyI

private theorem closedChartArc_eq {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {a b : ClosedChartArc chart}
    (hAnchor : a.anchor = b.anchor) (hLower : a.lower = b.lower) (hUpper : a.upper = b.upper) :
    a = b := by
  cases a
  cases b
  dsimp at hAnchor hLower hUpper
  cases hAnchor
  cases hLower
  cases hUpper
  rfl

theorem the_same_closed_arc_has_its_finite_vertex_cuts :
    ∀ (X : Type u) [TopologicalSpace X] (chart : X → OpenPartialHomeomorph X NNReal)
      (V : Finset X) (a : ClosedChartArc chart),
      leftEndpoint a ∈ V → rightEndpoint a ∈ V →
      ∃ (m : ℕ) (c : Fin m → ClosedChartArc chart),
        (∀ i, insideOriginalArc (c i) a ∧ isCell V (c i)) ∧
        (⋃ i, openArc (c i)) = closedArc a \ (V : Set X) := by
  classical
  intro X _ chart V a hlo hhi
  let S : Set (ClosedChartArc chart) := {b | insideOriginalArc b a ∧ isCell V b}
  let coords := vertexCoordinates V a
  let endpoints : ClosedChartArc chart → NNReal × NNReal := fun b => (b.lower, b.upper)
  have hFinite : S.Finite := by
    apply Set.Finite.of_injOn (f := endpoints) (t := (↑coords : Set NNReal) ×ˢ (↑coords : Set NNReal))
    · intro b hb
      obtain ⟨⟨hAnchor, hLow, hHigh⟩, hbLow, hbHigh, _⟩ :
        insideOriginalArc b a ∧ isCell V b := hb
      refine ⟨(mem_vertexCoordinates V a b.lower).mpr ⟨⟨hLow, b.proper.le.trans hHigh⟩, ?_⟩,
        (mem_vertexCoordinates V a b.upper).mpr ⟨⟨hLow.trans b.proper.le, hHigh⟩, ?_⟩⟩
      · simpa only [leftEndpoint, hAnchor] using hbLow
      · simpa only [rightEndpoint, hAnchor] using hbHigh
    · intro b hb d hd h
      exact closedChartArc_eq (hb.1.1.trans hd.1.1.symm)
        (congrArg Prod.fst h) (congrArg Prod.snd h)
    · exact coords.finite_toSet.prod coords.finite_toSet
  let choices := hFinite.toFinset
  let index := choices.equivFin
  let c : Fin choices.card → ClosedChartArc chart := fun i => (index.symm i).val
  have hEach (i : Fin choices.card) : insideOriginalArc (c i) a ∧ isCell V (c i) :=
    hFinite.mem_toFinset.mp (index.symm i).property
  refine ⟨choices.card, c, hEach, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hAnchor, hLow, hHigh⟩ := (hEach i).1
    obtain ⟨hSource, hCoord⟩ := (openArc_coordinates (c i) x).mp hi
    rw [hAnchor] at hSource hCoord
    exact ⟨(closedArc_coordinates a x).mpr
      ⟨hSource, hLow.trans hCoord.1.le, hCoord.2.le.trans hHigh⟩,
      fun hxV => Set.disjoint_left.mp (hEach i).2.2.2 hi hxV⟩
  · intro x hx
    obtain ⟨b, hb, hCell, hOpen⟩ :=
      the_actual_preceding_and_following_vertices_cut_the_same_arc X chart V a hlo hhi x hx
    have hMem : b ∈ choices := hFinite.mem_toFinset.mpr ⟨hb, hCell⟩
    exact mem_iUnion.mpr ⟨index ⟨b, hMem⟩, by
      simpa only [c, Equiv.symm_apply_apply] using hOpen⟩



private theorem cellClosureInterSubset {X : Type u} [TopologicalSpace X] [T2Space X]
    {chart : X → OpenPartialHomeomorph X NNReal} {V : Finset X} {a b : ClosedChartArc chart}
    (ha : isCell V a) (hb : isCell V b)
    (hClosure : closure (openArc a) = closedArc a)
    (hEnds : closedArc a \ openArc a = {leftEndpoint a, rightEndpoint a}) :
    closure (openArc a) ∩ openArc b ⊆ openArc a := by
  intro x hx
  by_contra hOutside
  have hEnd : x ∈ ({leftEndpoint a, rightEndpoint a} : Set X) := by
    rw [← hEnds, ← hClosure]
    exact ⟨hx.1, hOutside⟩
  have hVertex : x ∈ (V : Set X) := by
    rcases (show x = leftEndpoint a ∨ x = rightEndpoint a from by simpa using hEnd) with h | h
    · exact h.symm ▸ ha.1
    · exact h.symm ▸ ha.2.1
  exact Set.disjoint_left.mp hb.2.2 hx.2 hVertex

theorem the_same_overlapping_cells_have_equal_actual_endpoints :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (V : Finset X) (a b : ClosedChartArc chart),
      isCell V a → isCell V b →
      (openArc a ∩ openArc b).Nonempty →
      openArc a = openArc b ∧
        {leftEndpoint a, rightEndpoint a} = ({leftEndpoint b, rightEndpoint b} : Set X) := by
  intro X _ _ chart V a b ha hb hOverlap
  obtain ⟨_, haOpen, haConn, haClosure, haEnds, _⟩ :=
    the_actual_closed_chart_arc_has_its_open_cell_and_endpoints X chart a
  obtain ⟨_, hbOpen, hbConn, hbClosure, hbEnds, _⟩ :=
    the_actual_closed_chart_arc_has_its_open_cell_and_endpoints X chart b
  have hAB : openArc a ⊆ openArc b :=
    haConn.2.subset_of_closure_inter_subset hbOpen hOverlap
      (cellClosureInterSubset hb ha hbClosure hbEnds)
  have hBA : openArc b ⊆ openArc a :=
    hbConn.2.subset_of_closure_inter_subset haOpen (by rwa [inter_comm])
      (cellClosureInterSubset ha hb haClosure haEnds)
  have hOpen := Subset.antisymm hAB hBA
  refine ⟨hOpen, ?_⟩
  rw [← haEnds, ← hbEnds, ← haClosure, ← hbClosure, hOpen]

theorem the_actual_compact_atlas_has_its_finite_arc_subdivision :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (B : Set X)
      (chart : X → OpenPartialHomeomorph X NNReal), actualAtlas B chart →
      ∃ (n : ℕ) (arcs : Fin n → ClosedChartArc chart) (V : Finset X)
        (m : ℕ) (cells : Fin m → ClosedChartArc chart),
        finiteSubdivision B arcs V cells := by
  classical
  intro X _ _ _ B chart hAtlas
  obtain ⟨n, arcs, V, hCover, hVertices, hBoundary⟩ :=
    the_same_compact_space_has_its_finite_closed_arc_cover X B chart hAtlas
  have hCuts (i : Fin n) : ∃ (m : ℕ) (c : Fin m → ClosedChartArc chart),
      (∀ j, insideOriginalArc (c j) (arcs i) ∧ isCell V (c j)) ∧
      (⋃ j, openArc (c j)) = closedArc (arcs i) \ (V : Set X) := by
    apply the_same_closed_arc_has_its_finite_vertex_cuts X chart V (arcs i)
    · change leftEndpoint (arcs i) ∈ (V : Set X)
      rw [hVertices]
      exact ⟨i, Or.inl rfl⟩
    · change rightEndpoint (arcs i) ∈ (V : Set X)
      rw [hVertices]
      exact ⟨i, Or.inr rfl⟩
  choose sizes cuts hCut hUnion using hCuts
  let Candidate := Σ i : Fin n, Fin (sizes i)
  let candidate (i : Candidate) : ClosedChartArc chart := cuts i.1 i.2
  let selected : Finset (Set X) := Finset.univ.image (fun i : Candidate => openArc (candidate i))
  let index := selected.equivFin
  have hRep (s : {s : Set X // s ∈ selected}) :
      ∃ i : Candidate, openArc (candidate i) = s.val := by
    obtain ⟨i, _, h⟩ := Finset.mem_image.mp s.property
    exact ⟨i, h⟩
  choose representative hRepresentative using hRep
  let cells : Fin selected.card → ClosedChartArc chart := fun k =>
    candidate (representative (index.symm k))
  have hOpen (k : Fin selected.card) : openArc (cells k) = (index.symm k).val :=
    hRepresentative (index.symm k)
  have hCell (k : Fin selected.card) : isCell V (cells k) ∧
      ∃ i, insideOriginalArc (cells k) (arcs i) := by
    let r := representative (index.symm k)
    exact ⟨(hCut r.1 r.2).2, ⟨r.1, (hCut r.1 r.2).1⟩⟩
  refine ⟨n, arcs, V, selected.card, cells, hCover, hVertices, hBoundary, hCell, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨_, hO, hConn, hCl, hEnds, hNe⟩ :=
      the_actual_closed_chart_arc_has_its_open_cell_and_endpoints X chart (cells k)
    exact ⟨hO, hConn, hCl, hCl.symm ▸ hEnds, hNe⟩
  · intro j k hNe
    by_contra hDisjoint
    have hOverlap := not_disjoint_iff_nonempty_inter.mp hDisjoint
    have hEq := (the_same_overlapping_cells_have_equal_actual_endpoints X chart V (cells j) (cells k)
      (hCell j).1 (hCell k).1 hOverlap).1
    apply hNe
    apply index.symm.injective
    exact Subtype.ext ((hOpen j).symm.trans (hEq.trans (hOpen k)))
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact fun hv => Set.disjoint_left.mp (hCell k).1.2.2 hk hv
    · intro x hx
      obtain ⟨i, hi⟩ := hCover x
      have hxCut : x ∈ ⋃ j, openArc (cuts i j) := by
        rw [hUnion i]
        exact ⟨interior_subset hi, hx⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxCut
      let s := openArc (cuts i j)
      have hs : s ∈ selected := Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩
      let k := index ⟨s, hs⟩
      have hk : openArc (cells k) = s := by
        simpa only [k, Equiv.symm_apply_apply] using hOpen k
      exact mem_iUnion.mpr ⟨k, hk.symm ▸ hj⟩

theorem the_same_original_compactification_has_its_finite_arc_subdivision :
    ∀ (M : Type w) (P : Type z) [TopologicalSpace (M ⊕ P)] [CompactSpace (M ⊕ P)]
      [T2Space (M ⊕ P)] (z₀ : M)
      (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal)
      (reducer : OpenPartialHomeomorph (M ⊕ P) NNReal)
      (ordinary : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal),
      exactAtlas z₀ e reducer ordinary →
      ∃ chart : (M ⊕ P) → OpenPartialHomeomorph (M ⊕ P) NNReal,
        chart (Sum.inl z₀) = reducer ∧ (∀ p, chart (Sum.inr p) = e p) ∧
        (∀ (m : M) (hm : m ≠ z₀), chart (Sum.inl m) = ordinary ⟨m, hm⟩) ∧
        ∃ (n : ℕ) (arcs : Fin n → ClosedChartArc chart) (V : Finset (M ⊕ P))
          (k : ℕ) (cells : Fin k → ClosedChartArc chart),
          finiteSubdivision (distinguishedBoundary (P := P) z₀) arcs V cells := by
  classical
  intro M P _ _ _ z₀ e reducer ordinary hExact
  obtain ⟨hRSource, _, hOrdSource, hESource, hRZero, hOrdZero, hEZero⟩ := hExact
  let chart : (M ⊕ P) → OpenPartialHomeomorph (M ⊕ P) NNReal :=
    fun x => match x with
    | Sum.inl m => if hm : m = z₀ then reducer else ordinary ⟨m, hm⟩
    | Sum.inr p => e p
  have hReducer : chart (Sum.inl z₀) = reducer := by simp [chart]
  have hBroken (p : P) : chart (Sum.inr p) = e p := rfl
  have hOrdinary (m : M) (hm : m ≠ z₀) : chart (Sum.inl m) = ordinary ⟨m, hm⟩ := by
    simp [chart, hm]
  have hAtlas : actualAtlas (distinguishedBoundary (P := P) z₀) chart := by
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
  exact ⟨chart, hReducer, hBroken, hOrdinary,
    the_actual_compact_atlas_has_its_finite_arc_subdivision (M ⊕ P)
      (distinguishedBoundary (P := P) z₀) chart hAtlas⟩


end KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision
