import KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision

noncomputable section
open Set
open scoped _root_.Topology BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualBoundaryParity

universe u w z

open OriginalASDRankedCompactificationHasItsExactBoundary (exactAtlas distinguishedBoundary)
open OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision
  (actualAtlas ClosedChartArc leftEndpoint rightEndpoint openArc closedArc finiteSubdivision
    the_same_original_compactification_has_its_finite_arc_subdivision)

def incident {X : Type*} [TopologicalSpace X] {chart : X → OpenPartialHomeomorph X NNReal}
    {k : ℕ} (cells : Fin k → ClosedChartArc chart) (x : X) : Finset (Fin k) :=
  by
    classical
    exact Finset.univ.filter (fun i => x = leftEndpoint (cells i) ∨ x = rightEndpoint (cells i))

def boundaryVertices {X : Type*} (B : Set X) (V : Finset X) : Finset X :=
  by
    classical
    exact V.filter (fun x => x ∈ B)

def leftSide {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X NNReal)
    (x : X) (l : NNReal) : Set X := e.symm '' Ioo l (e x)

def rightSide {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X NNReal)
    (x : X) (h : NNReal) : Set X := e.symm '' Ioo (e x) h

def neighborhood {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X NNReal)
    (l h : NNReal) : Set X := e.symm '' Icc l h

def actualVertexWindow {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X NNReal) (V : Finset X) (x : X) (l h : NNReal) : Prop :=
  x ∈ e.source ∧ l ≤ e x ∧ e x < h ∧ (0 < e x → l < e x) ∧
    Icc l h ⊆ e.target ∧ neighborhood e l h ∩ (V : Set X) = {x}

private theorem closedWindowInNeighborhood (U : Set NNReal) (t : NNReal) (hU : U ∈ 𝓝 t) :
    ∃ l h : NNReal, l ≤ t ∧ t < h ∧ (0 < t → l < t) ∧ Icc l h ⊆ U := by
  by_cases hzero : t = 0
  · subst t
    obtain ⟨h, hPos, hSub⟩ :=
      mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hU)
    exact ⟨0, h, le_rfl, hPos, fun hlt => hlt, hSub⟩
  · have hPos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm hzero)
    obtain ⟨a, b, ⟨hat, htb⟩, hSub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0, hPos⟩ (exists_gt t)).mp hU
    obtain ⟨l, hal, hlt⟩ := exists_between hat
    obtain ⟨h, hth, hhb⟩ := exists_between htb
    exact ⟨l, h, hlt.le, hth, fun _ => hlt, fun _ hy =>
      hSub ⟨hal.trans_le hy.1, hy.2.trans_lt hhb⟩⟩

theorem the_same_actual_vertex_has_its_cut_free_chart_window :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
      (chart : X → OpenPartialHomeomorph X NNReal) (B : Set X) (V : Finset X) (x : X),
      actualAtlas B chart → x ∈ V →
      ∃ l h, actualVertexWindow (chart x) V x l h := by
  classical
  intro X _ _ chart B V x hAtlas hxV
  let e := chart x
  let removed : Set X := ↑(V.erase x)
  let U := e '' (e.source ∩ removedᶜ)
  have hxS : x ∈ e.source := (hAtlas x).1
  have hOpen : IsOpen U := e.isOpen_image_of_subset_source
    (e.open_source.inter (V.erase x).finite_toSet.isClosed.isOpen_compl) inter_subset_left
  have hxU : e x ∈ U := ⟨x, ⟨hxS, by simp [removed]⟩, rfl⟩
  obtain ⟨l, h, hlo, hhi, hPos, hU⟩ := closedWindowInNeighborhood U (e x) (hOpen.mem_nhds hxU)
  have hTarget : Icc l h ⊆ e.target := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hU hy
    exact e.map_source hz.1
  refine ⟨l, h, hxS, hlo, hhi, hPos, hTarget, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hV⟩
    obtain ⟨z, hz, rfl⟩ := hU ht
    rw [e.left_inv hz.1] at hV ⊢
    apply mem_singleton_iff.mpr
    by_contra hNe
    exact hz.2 (Finset.mem_erase.mpr ⟨hNe, hV⟩)
  · intro hy
    rw [mem_singleton_iff.mp hy]
    exact ⟨⟨e x, ⟨hlo, hhi.le⟩, e.left_inv hxS⟩, hxV⟩

private theorem sideSubsetComplement {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X NNReal) (V : Finset X) (x : X) (l h : NNReal)
    (hWin : actualVertexWindow e V x l h) (J : Set NNReal)
    (hJ : J ⊆ Icc l h) (hNe : e x ∉ J) :
    e.symm '' J ⊆ (V : Set X)ᶜ := by
  obtain ⟨_, _, _, _, hTarget, hUnique⟩ := hWin
  rintro y ⟨t, ht, rfl⟩ hyV
  have hyEq : e.symm t = x := by
    apply mem_singleton_iff.mp
    rw [← hUnique]
    exact ⟨⟨t, hJ ht, rfl⟩, hyV⟩
  have htEq : t = e x := by rw [← hyEq, e.right_inv (hTarget (hJ ht))]
  exact hNe (htEq ▸ ht)

private theorem leftIntervalSubsetWindow {l c h : NNReal} (hhi : c < h) :
    Ioo l c ⊆ Icc l h :=
  fun _ ht => ⟨ht.1.le, (ht.2.trans hhi).le⟩

private theorem rightIntervalSubsetWindow {l c h : NNReal} (hlo : l ≤ c) :
    Ioo c h ⊆ Icc l h :=
  fun _ ht => ⟨hlo.trans ht.1.le, ht.2.le⟩

theorem the_actual_vertex_window_has_its_connected_sides :
    ∀ (X : Type u) [TopologicalSpace X] (e : OpenPartialHomeomorph X NNReal)
      (V : Finset X) (x : X) (l h : NNReal), actualVertexWindow e V x l h →
      IsOpen (leftSide e x l) ∧ IsOpen (rightSide e x h) ∧
      IsPreconnected (leftSide e x l) ∧ IsConnected (rightSide e x h) ∧
      ((leftSide e x l).Nonempty ↔ 0 < e x) ∧
      leftSide e x l ⊆ (V : Set X)ᶜ ∧ rightSide e x h ⊆ (V : Set X)ᶜ := by
  intro X _ e V x l h hWin
  have hWindow := hWin
  obtain ⟨_, hlo, hhi, hPos, hTarget, _⟩ := hWindow
  have hL := leftIntervalSubsetWindow (l := l) hhi
  have hR := rightIntervalSubsetWindow (h := h) hlo
  have hLT := hL.trans hTarget
  have hRT := hR.trans hTarget
  refine ⟨e.isOpen_image_symm_of_subset_target isOpen_Ioo hLT,
    e.isOpen_image_symm_of_subset_target isOpen_Ioo hRT,
    isPreconnected_Ioo.image e.symm (e.continuousOn_symm.mono hLT),
    (isConnected_Ioo hhi).image e.symm (e.continuousOn_symm.mono hRT),
    ?_, sideSubsetComplement e V x l h hWin _ hL (fun ht => (lt_irrefl _) ht.2),
    sideSubsetComplement e V x l h hWin _ hR (fun ht => (lt_irrefl _) ht.1)⟩
  constructor
  · rintro ⟨_, t, ht, _⟩
    exact (show 0 ≤ l from zero_le).trans_lt (ht.1.trans ht.2)
  · intro ht
    exact (nonempty_Ioo.mpr (hPos ht)).image e.symm

private theorem memIncident {X : Type u} [TopologicalSpace X]
    {chart : X → OpenPartialHomeomorph X NNReal} {k : ℕ}
    (cells : Fin k → ClosedChartArc chart) (x : X) (i : Fin k) :
    i ∈ incident cells x ↔ x = leftEndpoint (cells i) ∨ x = rightEndpoint (cells i) := by
  classical
  simp [incident]

theorem the_same_connected_complement_piece_selects_its_actual_cell :
    ∀ (X : Type u) [TopologicalSpace X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart),
      finiteSubdivision B arcs V cells → ∀ S : Set X, IsConnected S → S ⊆ (V : Set X)ᶜ →
        ∃! i, S ⊆ openArc (cells i) := by
  intro X _ chart B n k arcs V cells hSub S hConn hSV
  obtain ⟨_, _, _, hCells, hTop, hDisj, hCover⟩ := hSub
  obtain ⟨x, hx⟩ := hConn.1
  have hCovered : x ∈ ⋃ i, openArc (cells i) := hCover.symm ▸ hSV hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hCovered
  have hSubset : S ⊆ openArc (cells i) := by
    apply hConn.2.subset_of_closure_inter_subset (hTop i).1 ⟨x, hx, hi⟩
    intro y hy
    by_contra hOut
    have hEnd : y ∈ ({leftEndpoint (cells i), rightEndpoint (cells i)} : Set X) := by
      rw [← (hTop i).2.2.2.1]
      exact ⟨hy.1, hOut⟩
    have hV : y ∈ (V : Set X) := by
      rcases (show y = leftEndpoint (cells i) ∨ y = rightEndpoint (cells i) from by
        simpa using hEnd) with h | h
      · exact h.symm ▸ (hCells i).1.1
      · exact h.symm ▸ (hCells i).1.2.1
    exact hSV hy.2 hV
  refine ⟨i, hSubset, ?_⟩
  intro j hj
  by_contra hNe
  exact Set.disjoint_left.mp (hDisj j i hNe) (hj hx) hi

private theorem vertex_mem_closure_side {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X NNReal) (x : X) (lo hi : NNReal)
    (hxS : x ∈ e.source) (hProper : lo < hi) (hTarget : Icc lo hi ⊆ e.target)
    (hxI : e x ∈ Icc lo hi) : x ∈ closure (e.symm '' Ioo lo hi) := by
  have hCl : closure (Ioo lo hi) = Icc lo hi := closure_Ioo hProper.ne
  have hCont : ContinuousOn e.symm (closure (Ioo lo hi)) :=
    hCl ▸ (e.continuousOn_symm.mono hTarget)
  apply hCont.image_closure
  exact ⟨e x, hCl.symm ▸ hxI, e.left_inv hxS⟩


private theorem vertexSides_mem_nhds {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X NNReal) (V : Finset X) (x : X) (l h : NNReal)
    (hWin : actualVertexWindow e V x l h) :
    ({x} ∪ (leftSide e x l ∪ rightSide e x h) : Set X) ∈ 𝓝 x := by
  obtain ⟨hxS, hlo, hhi, hPos, hTarget, _⟩ := hWin
  have hLift (J : Set NNReal) (hJ : J ⊆ Icc l h) (hN : J ∈ 𝓝 (e x))
      (hSub : e.symm '' J ⊆ ({x} ∪ (leftSide e x l ∪ rightSide e x h) : Set X)) :
      ({x} ∪ (leftSide e x l ∪ rightSide e x h) : Set X) ∈ 𝓝 x := by
    apply Filter.mem_of_superset _ hSub
    rw [e.symm_image_eq_source_inter_preimage (hJ.trans hTarget)]
    exact Filter.inter_mem (e.open_source.mem_nhds hxS) ((e.continuousAt hxS).preimage_mem_nhds hN)
  by_cases hp : 0 < e x
  · have hlt := hPos hp
    apply hLift (Ioo l h) Ioo_subset_Icc_self (Ioo_mem_nhds hlt hhi)
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_trichotomy t (e x) with hLeft | rfl | hRight
    · exact Or.inr (Or.inl ⟨t, ⟨ht.1, hLeft⟩, rfl⟩)
    · exact Or.inl (mem_singleton_iff.mpr (e.left_inv hxS))
    · exact Or.inr (Or.inr ⟨t, ⟨hRight, ht.2⟩, rfl⟩)
  · have hz : e x = 0 := le_antisymm (le_of_not_gt hp) zero_le
    have hl : l = 0 := le_antisymm (hz ▸ hlo) zero_le
    apply hLift (Iio h) (fun _ ht => ⟨hl.symm ▸ zero_le, ht.le⟩) (Iio_mem_nhds hhi)
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le (show e x ≤ t from hz.symm ▸ zero_le) with hEq | hRight
    · exact Or.inl (mem_singleton_iff.mpr (hEq ▸ e.left_inv hxS))
    · exact Or.inr (Or.inr ⟨t, ⟨hRight, ht⟩, rfl⟩)

/-- A tail at the actual endpoint lies in the vertex chart. The remaining compact arc avoids the vertex. -/
private theorem actualEndpointTail {X : Type u} [TopologicalSpace X] [T2Space X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart)
    (e : OpenPartialHomeomorph X NNReal) (x : X) (hxS : x ∈ e.source)
    (hxEnd : x = leftEndpoint a ∨ x = rightEndpoint a) :
    ∃ T F : Set X, IsPreconnected T ∧ T ⊆ e.source ∧ T ⊆ openArc a ∧
      IsCompact F ∧ x ∉ F ∧ openArc a ⊆ T ∪ F := by
  let g := chart a.anchor
  let U := g.target ∩ g.symm ⁻¹' e.source
  have hU : IsOpen U := g.continuousOn_symm.isOpen_inter_preimage g.open_target e.open_source
  have hLoT : a.lower ∈ g.target := a.inside ⟨le_rfl, a.proper.le⟩
  have hHiT : a.upper ∈ g.target := a.inside ⟨a.proper.le, le_rfl⟩
  have hTail {l h : NNReal} (hInside : Ioo l h ⊆ Ioo a.lower a.upper) (hNear : Icc l h ⊆ U) :
      IsPreconnected (g.symm '' Ioo l h) ∧
        g.symm '' Ioo l h ⊆ e.source ∧ g.symm '' Ioo l h ⊆ openArc a := by
    have hTarget : Ioo l h ⊆ g.target := fun t ht => (hNear (Ioo_subset_Icc_self ht)).1
    exact ⟨isPreconnected_Ioo.image g.symm (g.continuousOn_symm.mono hTarget),
      by
        rintro _ ⟨t, ht, rfl⟩
        exact (hNear (Ioo_subset_Icc_self ht)).2,
      image_mono hInside⟩
  have hFar {l h q : NNReal} (hInside : Icc l h ⊆ Icc a.lower a.upper)
      (hqT : q ∈ g.target) (hNot : q ∉ Icc l h) (hx : x = g.symm q) :
      IsCompact (g.symm '' Icc l h) ∧ x ∉ g.symm '' Icc l h := by
    have hTarget := hInside.trans a.inside
    refine ⟨isCompact_Icc.image_of_continuousOn (g.continuousOn_symm.mono hTarget), ?_⟩
    rintro ⟨t, ht, heq⟩
    have htq : t = q := g.symm.injOn (hTarget ht) hqT (heq.trans hx)
    exact hNot (htq ▸ ht)
  rcases hxEnd with hx | hx
  · have hUlo : a.lower ∈ U := ⟨hLoT, by
      change g.symm a.lower ∈ e.source
      rw [← (show x = g.symm a.lower from hx)]
      exact hxS⟩
    obtain ⟨l, h, hLow, hHigh, _, hInterval⟩ := closedWindowInNeighborhood (U ∩ Iio a.upper)
      a.lower (Filter.inter_mem (hU.mem_nhds hUlo) (Iio_mem_nhds a.proper))
    have hSplit : h < a.upper := (hInterval ⟨hLow.trans hHigh.le, le_rfl⟩).2
    obtain ⟨hc, hSource, hCell⟩ := hTail (l := a.lower) (h := h)
      (fun t ht => ⟨ht.1, ht.2.trans hSplit⟩)
      (fun t ht => (hInterval ⟨hLow.trans ht.1, ht.2⟩).1)
    obtain ⟨hCompact, hAvoid⟩ := hFar (l := h) (h := a.upper) (q := a.lower)
      (Icc_subset_Icc hHigh.le le_rfl) hLoT (fun hh => (not_le_of_gt hHigh) hh.1) hx
    refine ⟨g.symm '' Ioo a.lower h, g.symm '' Icc h a.upper,
      hc, hSource, hCell, hCompact, hAvoid, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge t h with hh | hh
    · exact Or.inl ⟨t, ⟨ht.1, hh⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨hh, ht.2.le⟩, rfl⟩
  · have hUhi : a.upper ∈ U := ⟨hHiT, by
      change g.symm a.upper ∈ e.source
      rw [← (show x = g.symm a.upper from hx)]
      exact hxS⟩
    obtain ⟨l, h, hLow, hHigh, hPositive, hInterval⟩ := closedWindowInNeighborhood (U ∩ Ioi a.lower)
      a.upper (Filter.inter_mem (hU.mem_nhds hUhi) (Ioi_mem_nhds a.proper))
    have hSplit : a.lower < l := (hInterval ⟨le_rfl, hLow.trans hHigh.le⟩).2
    have hStrict : l < a.upper := hPositive ((show 0 ≤ a.lower from zero_le).trans_lt a.proper)
    obtain ⟨hc, hSource, hCell⟩ := hTail (l := l) (h := a.upper)
      (fun t ht => ⟨hSplit.trans ht.1, ht.2⟩)
      (fun t ht => (hInterval ⟨ht.1, ht.2.trans hHigh.le⟩).1)
    obtain ⟨hCompact, hAvoid⟩ := hFar (l := a.lower) (h := l) (q := a.upper)
      (Icc_subset_Icc le_rfl hStrict.le) hHiT (fun hh => (not_le_of_gt hStrict) hh.2) hx
    refine ⟨g.symm '' Ioo l a.upper, g.symm '' Icc a.lower l,
      hc, hSource, hCell, hCompact, hAvoid, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge l t with hh | hh
    · exact Or.inl ⟨t, ⟨hh, ht.2⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨ht.1.le, hh⟩, rfl⟩

private theorem sameCellCannotContainBothSides {X : Type u} [TopologicalSpace X] [T2Space X]
    {chart : X → OpenPartialHomeomorph X NNReal} (a : ClosedChartArc chart)
    (e : OpenPartialHomeomorph X NNReal) (V : Finset X) (x : X) (l h : NNReal)
    (hWin : actualVertexWindow e V x l h)
    (hxEnd : x = leftEndpoint a ∨ x = rightEndpoint a) (hxOutside : x ∉ openArc a)
    (hLo : l < e x) (hLeft : leftSide e x l ⊆ openArc a) (hRight : rightSide e x h ⊆ openArc a) :
    False := by
  obtain ⟨hxS, hlo, hhi, _, hTarget, _⟩ := hWin
  obtain ⟨T, F, hConn, hTS, hTO, hFCompact, hxF, hCover⟩ := actualEndpointTail a e x hxS hxEnd
  have hAvoid : Fᶜ ∈ 𝓝 x := hFCompact.isClosed.isOpen_compl.mem_nhds hxF
  have hLC : x ∈ closure (leftSide e x l) :=
    vertex_mem_closure_side e x l (e x) hxS hLo (fun t ht => hTarget ⟨ht.1, ht.2.trans hhi.le⟩)
      ⟨hlo, le_rfl⟩
  have hRC : x ∈ closure (rightSide e x h) :=
    vertex_mem_closure_side e x (e x) h hxS hhi (fun t ht => hTarget ⟨hlo.trans ht.1, ht.2⟩)
      ⟨le_rfl, hhi.le⟩
  obtain ⟨y, hyAvoid, hySide⟩ := mem_closure_iff_nhds.mp hLC _ hAvoid
  obtain ⟨z, hzAvoid, hzSide⟩ := mem_closure_iff_nhds.mp hRC _ hAvoid
  have hyT : y ∈ T := (hCover (hLeft hySide)).resolve_right hyAvoid
  have hzT : z ∈ T := (hCover (hRight hzSide)).resolve_right hzAvoid
  have hyLt : e y < e x := by
    obtain ⟨t, ht, rfl⟩ := hySide
    rw [e.right_inv (hTarget (leftIntervalSubsetWindow hhi ht))]
    exact ht.2
  have hzLt : e x < e z := by
    obtain ⟨t, ht, rfl⟩ := hzSide
    rw [e.right_inv (hTarget (rightIntervalSubsetWindow hlo ht))]
    exact ht.1
  -- The connected tail would contain the vertex coordinate between the two side coordinates.
  have hImage : IsPreconnected (e '' T) := hConn.image e (e.continuousOn.mono hTS)
  have ht : e x ∈ e '' T :=
    hImage.ordConnected.out ⟨y, hyT, rfl⟩ ⟨z, hzT, rfl⟩ ⟨hyLt.le, hzLt.le⟩
  obtain ⟨u, hu, huEq⟩ := ht
  have hEq : u = x := e.injOn (hTS hu) hxS huEq
  exact hxOutside (hEq ▸ hTO hu)



theorem the_actual_cell_incidence_is_exactly_the_chart_sides :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart) (x : X),
      actualAtlas B chart → finiteSubdivision B arcs V cells → x ∈ V →
      ∃ l h, actualVertexWindow (chart x) V x l h ∧
        (∀ i, i ∈ incident cells x ↔
          ((leftSide (chart x) x l).Nonempty ∧ leftSide (chart x) x l ⊆ openArc (cells i)) ∨
          rightSide (chart x) x h ⊆ openArc (cells i)) ∧
        ∀ i, (leftSide (chart x) x l).Nonempty →
          leftSide (chart x) x l ⊆ openArc (cells i) →
          ¬ (rightSide (chart x) x h ⊆ openArc (cells i)) := by
  intro X _ _ chart B n k arcs V cells x hAtlas hSub hxV
  let e := chart x
  obtain ⟨l, h, hWin⟩ := the_same_actual_vertex_has_its_cut_free_chart_window X chart B V x hAtlas hxV
  have hWinData := hWin
  obtain ⟨hxS, hlo, hhi, hPos, hTarget, _⟩ := hWinData
  obtain ⟨_, _, hLeftConn, hRightConn, hNonempty, hLeftV, hRightV⟩ :=
    the_actual_vertex_window_has_its_connected_sides X e V x l h hWin
  have hSubData := hSub
  obtain ⟨_, _, _, hCells, hTop, hDisjoint, _⟩ := hSubData
  have hxOutside (i : Fin k) : x ∉ openArc (cells i) :=
    fun hx => Set.disjoint_left.mp (hCells i).1.2.2 hx hxV
  have hSideContained (i : Fin k) (S : Set X) (hConn : IsConnected S)
      (hOutside : S ⊆ (V : Set X)ᶜ) (hMeet : (S ∩ openArc (cells i)).Nonempty) :
      S ⊆ openArc (cells i) := by
    obtain ⟨j, hj, _⟩ :=
      the_same_connected_complement_piece_selects_its_actual_cell X chart B n k arcs V cells
        hSub S hConn hOutside
    obtain ⟨y, hyS, hyC⟩ := hMeet
    by_cases hEq : j = i
    · exact hEq ▸ hj
    · exact (Set.disjoint_left.mp (hDisjoint j i hEq) (hj hyS) hyC).elim
  have hLCl (hN : (leftSide e x l).Nonempty) : x ∈ closure (leftSide e x l) :=
    vertex_mem_closure_side e x l (e x) hxS (hPos (hNonempty.mp hN))
      (fun _ ht => hTarget ⟨ht.1, ht.2.trans hhi.le⟩) ⟨hlo, le_rfl⟩
  have hRCl : x ∈ closure (rightSide e x h) :=
    vertex_mem_closure_side e x (e x) h hxS hhi
      (fun _ ht => hTarget ⟨hlo.trans ht.1, ht.2⟩) ⟨le_rfl, hhi.le⟩
  have hIncident (i : Fin k) (hxCl : x ∈ closure (openArc (cells i))) :
      i ∈ incident cells x := by
    apply (memIncident cells x i).mpr
    have hxE : x ∈ ({leftEndpoint (cells i), rightEndpoint (cells i)} : Set X) := by
      rw [← (hTop i).2.2.2.1]
      exact ⟨hxCl, hxOutside i⟩
    simpa using hxE
  refine ⟨l, h, hWin, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      have hxCl : x ∈ closure (openArc (cells i)) := by
        rw [(hTop i).2.2.1]
        rcases (memIncident cells x i).mp hi with hx | hx
        · rw [hx]
          exact ⟨(cells i).lower, ⟨le_rfl, (cells i).proper.le⟩, rfl⟩
        · rw [hx]
          exact ⟨(cells i).upper, ⟨(cells i).proper.le, le_rfl⟩, rfl⟩
      obtain ⟨y, hy, hyCell⟩ := mem_closure_iff_nhds.mp hxCl _
        (vertexSides_mem_nhds e V x l h hWin)
      rcases hy with hyx | hyLeft | hyRight
      · have hEq := mem_singleton_iff.mp hyx
        exact (hxOutside i (hEq ▸ hyCell)).elim
      · have hN : (leftSide e x l).Nonempty := ⟨y, hyLeft⟩
        exact Or.inl ⟨hN, hSideContained i _ ⟨hN, hLeftConn⟩ hLeftV ⟨y, hyLeft, hyCell⟩⟩
      · exact Or.inr (hSideContained i _ hRightConn hRightV ⟨y, hyRight, hyCell⟩)
    · rintro (⟨hN, hL⟩ | hR)
      · exact hIncident i (closure_mono hL (hLCl hN))
      · exact hIncident i (closure_mono hR hRCl)
  · intro i hN hL hR
    have hi := hIncident i (closure_mono hR hRCl)
    exact sameCellCannotContainBothSides (cells i) e V x l h hWin
      ((memIncident cells x i).mp hi) (hxOutside i) (hPos (hNonempty.mp hN)) hL hR

theorem the_actual_vertices_have_their_one_or_two_incident_cells :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart)
      (V : Finset X) (cells : Fin k → ClosedChartArc chart), actualAtlas B chart →
      finiteSubdivision B arcs V cells →
      ∀ x ∈ V, (x ∈ B → (incident cells x).card = 1) ∧ (x ∉ B → (incident cells x).card = 2) := by
  classical
  intro X _ _ chart B n k arcs V cells hAtlas hSub x hxV
  let e := chart x
  obtain ⟨l, h, hWin, hInc, hNoBoth⟩ :=
    the_actual_cell_incidence_is_exactly_the_chart_sides X chart B n k arcs V cells x hAtlas hSub hxV
  obtain ⟨_, _, hLeftConn, hRightConn, hNonempty, hLeftV, hRightV⟩ :=
    the_actual_vertex_window_has_its_connected_sides X e V x l h hWin
  have hZero : e x = 0 ↔ x ∈ B := (hAtlas x).2 x (hAtlas x).1
  obtain ⟨r, hr, hrUnique⟩ :=
    the_same_connected_complement_piece_selects_its_actual_cell X chart B n k arcs V cells
      hSub (rightSide e x h) hRightConn hRightV
  constructor
  · intro hxB
    have hLFalse : ¬ (leftSide e x l).Nonempty := by
      intro hN
      have hp := hNonempty.mp hN
      rw [hZero.mpr hxB] at hp
      exact (lt_irrefl _) hp
    have hEqual : incident cells x = {r} := by
      ext i
      rw [hInc, Finset.mem_singleton]
      constructor
      · rintro (⟨hN, _⟩ | hR)
        · exact (hLFalse hN).elim
        · exact hrUnique i hR
      · rintro rfl
        exact Or.inr hr
    rw [hEqual, Finset.card_singleton]
  · intro hxB
    have hp : 0 < e x := lt_of_le_of_ne zero_le (Ne.symm (fun hzero => hxB (hZero.mp hzero)))
    have hN := hNonempty.mpr hp
    obtain ⟨j, hj, hjUnique⟩ :=
      the_same_connected_complement_piece_selects_its_actual_cell X chart B n k arcs V cells
        hSub (leftSide e x l) ⟨hN, hLeftConn⟩ hLeftV
    have hNe : j ≠ r := by
      intro heq
      exact hNoBoth j hN hj (heq.symm ▸ hr)
    have hEqual : incident cells x = {j, r} := by
      ext i
      rw [hInc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hL⟩ | hR)
        · exact Or.inl (hjUnique i hL)
        · exact Or.inr (hrUnique i hR)
      · rintro (rfl | rfl)
        · exact Or.inl ⟨hN, hj⟩
        · exact Or.inr hr
    rw [hEqual, Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hNe),
      Finset.card_singleton]



theorem the_same_finite_arcs_give_the_actual_incidence_sum :
    ∀ (X : Type u) [TopologicalSpace X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart) (V : Finset X)
      (cells : Fin k → ClosedChartArc chart), finiteSubdivision B arcs V cells →
      (∑ x ∈ V, (incident cells x).card) = 2 * k := by
  classical
  intro X _ chart B n k arcs V cells hSub
  obtain ⟨_, _, _, hCells, hTop, _, _⟩ := hSub
  let P (x : X) (i : Fin k) : Prop := x = leftEndpoint (cells i) ∨ x = rightEndpoint (cells i)
  have hCount (x : X) : (incident cells x).card = ∑ i : Fin k, if P x i then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  have hLocal (i : Fin k) : (∑ x ∈ V, if P x i then 1 else 0) = 2 := by
    rw [Finset.sum_boole]
    have hVleft := (hCells i).1.1
    have hVright := (hCells i).1.2.1
    have hFilter : V.filter (fun x => P x i) = {leftEndpoint (cells i), rightEndpoint (cells i)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P]
      constructor
      · exact And.right
      · rintro (rfl | rfl)
        · exact ⟨hVleft, Or.inl rfl⟩
        · exact ⟨hVright, Or.inr rfl⟩
    rw [hFilter, Finset.card_insert_of_notMem (by
      simpa only [Finset.mem_singleton] using (hTop i).2.2.2.2), Finset.card_singleton]
    norm_num
  calc
    (∑ x ∈ V, (incident cells x).card) =
        ∑ x ∈ V, ∑ i : Fin k, if P x i then 1 else 0 :=
      Finset.sum_congr rfl (fun x _ => hCount x)
    _ = ∑ i : Fin k, ∑ x ∈ V, if P x i then 1 else 0 := Finset.sum_comm
    _ = ∑ _i : Fin k, 2 := Finset.sum_congr rfl (fun i _ => hLocal i)
    _ = 2 * k := by simp [Nat.mul_comm]

theorem the_same_compactification_boundary_has_even_cardinality :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (chart : X → OpenPartialHomeomorph X NNReal)
      (B : Set X) (n k : ℕ) (arcs : Fin n → ClosedChartArc chart) (V : Finset X)
      (cells : Fin k → ClosedChartArc chart), actualAtlas B chart →
      finiteSubdivision B arcs V cells →
      ((boundaryVertices B V : Finset X) : Set X) = B ∧ Even (boundaryVertices B V).card := by
  classical
  intro X _ _ chart B n k arcs V cells hAtlas hSub
  have hBoundary : B ⊆ (V : Set X) := hSub.2.2.1
  have hDegrees := the_actual_vertices_have_their_one_or_two_incident_cells
    X chart B n k arcs V cells hAtlas hSub
  have hEven : Even (∑ x ∈ V, (incident cells x).card) := by
    rw [the_same_finite_arcs_give_the_actual_incidence_sum X chart B n k arcs V cells hSub]
    exact ⟨k, two_mul k⟩
  constructor
  · ext x
    simp only [Finset.mem_coe, boundaryVertices, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hBoundary hx
  · let degree (x : X) := (incident cells x).card
    let inside := V.filter (fun x => x ∉ B)
    have hBoundarySum : (∑ x ∈ boundaryVertices B V, degree x) = (boundaryVertices B V).card := by
      calc
        _ = ∑ _x ∈ boundaryVertices B V, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro x hx
          have h := Finset.mem_filter.mp (show x ∈ V.filter (fun y => y ∈ B) from hx)
          exact (hDegrees x h.1).1 h.2
        _ = _ := by simp
    have hInsideSum : (∑ x ∈ inside, degree x) = inside.card * 2 := by
      calc
        _ = ∑ _x ∈ inside, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro x hx
          have h := Finset.mem_filter.mp (show x ∈ V.filter (fun y => y ∉ B) from hx)
          exact (hDegrees x h.1).2 h.2
        _ = _ := by simp [Nat.mul_comm]
    have hSplit := Finset.sum_filter_add_sum_filter_not V (fun x => x ∈ B) degree
    change (∑ x ∈ boundaryVertices B V, degree x) + (∑ x ∈ inside, degree x) =
      ∑ x ∈ V, degree x at hSplit
    have hParity : Even ((boundaryVertices B V).card + inside.card * 2) := by
      rw [← hBoundarySum, ← hInsideSum, hSplit]
      exact hEven
    exact (Nat.even_add.mp hParity).2 ⟨inside.card, by omega⟩

theorem the_same_original_broken_boundary_is_finite_and_odd :
    ∀ (M : Type w) (P : Type z) [TopologicalSpace (M ⊕ P)] [CompactSpace (M ⊕ P)]
      [T2Space (M ⊕ P)] (z₀ : M) (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal)
      (reducer : OpenPartialHomeomorph (M ⊕ P) NNReal)
      (ordinary : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal),
      exactAtlas z₀ e reducer ordinary →
      Finite P ∧ Odd (Nat.card P) := by
  classical
  intro M P _ _ _ z₀ e reducer ordinary hExact
  obtain ⟨chart, hReducer, hBroken, hOrdinary, n, arcs, V, k, cells, hSub⟩ :=
    the_same_original_compactification_has_its_finite_arc_subdivision M P z₀ e reducer ordinary hExact
  let B := distinguishedBoundary (P := P) z₀
  have hAtlas : actualAtlas B chart := by
    obtain ⟨hRSource, _, hOrdSource, hESource, hRZero, hOrdZero, hEZero⟩ := hExact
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
  obtain ⟨hB, hEven⟩ :=
    the_same_compactification_boundary_has_even_cardinality (M ⊕ P) chart B n k arcs V cells hAtlas hSub
  let s := boundaryVertices B V
  have hIn (p : P) : Sum.inr p ∈ s := by
    change Sum.inr p ∈ (s : Set (M ⊕ P))
    rw [hB]
    exact Or.inr (Set.mem_range_self p)
  have : Finite P := Finite.of_injective (fun p : P => (⟨Sum.inr p, hIn p⟩ : ↥s))
    (fun p q h => Sum.inr.inj (congrArg Subtype.val h))
  let _ : Fintype P := Fintype.ofFinite P
  let r : Finset (M ⊕ P) := Finset.univ.image Sum.inr
  have hrCoerce : (r : Set (M ⊕ P)) = Set.range Sum.inr := by
    ext x
    simp [r]
  have hS : s = insert (Sum.inl z₀) r := by
    apply Finset.coe_injective
    change (s : Set (M ⊕ P)) = (↑(insert (Sum.inl z₀) r) : Set (M ⊕ P))
    rw [Finset.coe_insert, hrCoerce, hB]
    rfl
  have hNot : Sum.inl z₀ ∉ r := by
    change Sum.inl z₀ ∉ (r : Set (M ⊕ P))
    rw [hrCoerce]
    rintro ⟨_, h⟩
    cases h
  have hCard : r.card = Nat.card P := by
    rw [Nat.card_eq_fintype_card]
    change (Finset.univ.image (Sum.inr : P → M ⊕ P)).card = Fintype.card P
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
  change Even s.card at hEven
  rw [hS, Finset.card_insert_of_notMem hNot, hCard] at hEven
  exact ⟨inferInstance, Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEven)⟩



end KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualBoundaryParity
