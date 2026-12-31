import KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges
import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionOrientedNormalFrame
open ASDNormalConventions (axisCoordinates)
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase

open private coordinateTests from
  KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The ordered normal coordinates are unbranched on the entire disk. -/
private theorem planeCoordinates (x v : Model 2) :
    baseCoordinates (axisCoordinates x + normalInclusion v) = x ∧
    normalRadius (axisCoordinates x + normalInclusion v) = ‖v‖ := by
  have h : normalProjection (axisCoordinates x + normalInclusion v) = v := by
    ext i
    fin_cases i <;>
      simp [normalProjection, normalInclusion, axisCoordinates,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  constructor
  · ext i
    fin_cases i <;>
      simp [baseCoordinates, axisCoordinates, normalInclusion,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  · rw [← (coordinateTests _).2, h]

private theorem recoverCoordinates (w : Model 4) :
    axisCoordinates (baseCoordinates w) + normalInclusion (normalProjection w) = w := by
  ext i
  fin_cases i <;>
    simp [axisCoordinates, baseCoordinates, normalInclusion, normalProjection,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem axisSource (C : AdaptedNormalChart G)
    (W : Set (Model 2)) (s : ℝ) (hs : 0 < s)
    (hsrc : C.chart.source =
      {w | baseCoordinates w ∈ W ∧ normalRadius w < s / 2})
    (x : Model 2) (hx : x ∈ W) :
    axisCoordinates x ∈ C.chart.source ∧
    baseCoordinates (axisCoordinates x) = x ∧
    normalRadius (axisCoordinates x) = 0 ∧
    C.chart (axisCoordinates x) ∈ range (Completion.surfaceMap d) := by
  have hv : baseCoordinates (axisCoordinates x) = x ∧
      normalRadius (axisCoordinates x) = 0 := by
    simpa using planeCoordinates x 0
  have hm : axisCoordinates x ∈ C.chart.source := by
    rw [hsrc, mem_ofPred_eq, hv.1, hv.2]
    exact ⟨hx, half_pos hs⟩
  refine ⟨hm, hv.1, hv.2, (C.surface_iff _ hm).mpr ?_⟩
  simp [axisCoordinates, EuclideanSpace.basisFun_apply]

/-- At the center the projected value is known before the image of the
axis itself has been identified. This avoids presupposing that P fixes it. -/
private theorem fixesSurface
    (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : Completion.Ambient d → Completion.Ambient d)
    (O : ℝ → Set (Completion.Ambient d))
    (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
    (hs : 0 < s)
    (hW : ∀ t, (surfaceChart d t).symm t ∈ W t)
    (hid : ∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a))
    (hL : ∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t)
    (hsrc : ∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2})
    (hread : ∀ t, ∀ w ∈ (D' t).chart.source,
      P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
      (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) :
    ∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p := by
  intro p
  let x := (surfaceChart d p).symm p
  obtain ⟨hm, hb, hz, _⟩ := axisSource (D' p) (W p) s hs (hsrc p) x (hW p)
  obtain ⟨hp, ho⟩ := hread p _ hm
  have ht := (surfaceChart_spec d p).2.1
  have he : surfaceChart d p x = p := (surfaceChart d p).right_inv ht
  rw [hb, hL p, comp_apply, he] at hp
  obtain ⟨a, ha, hu⟩ := exists_between (half_pos hs)
  have hmem := (ho a ha).mpr (hz.trans_lt ha)
  have hh := hid a ha hu hmem
  rw [comp_apply, hp] at hh
  exact hh

private theorem baseInjective (G : Completion.Geometry d)
    (t : Completion.Surface d) (W : Set (Model 2))
    (L : Model 2 → Completion.Ambient d)
    (hW : W ⊆ (surfaceChart d t).source)
    (hL : L = Completion.surfaceMap d ∘ surfaceChart d t) :
    InjOn L W := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro x hx y hy he
  rw [hL, comp_apply, comp_apply] at he
  exact (surfaceChart d t).injOn (hW hx) (hW hy)
    (G.surfaceEmbedding.isEmbedding.injective he)

private theorem identifyAxis (C : AdaptedNormalChart G)
    (W : Set (Model 2)) (s : ℝ)
    (P : Completion.Ambient d → Completion.Ambient d)
    (L : Model 2 → Completion.Ambient d)
    (hs : 0 < s)
    (hfix : ∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p)
    (hsrc : C.chart.source =
      {w | baseCoordinates w ∈ W ∧ normalRadius w < s / 2})
    (hread : ∀ w ∈ C.chart.source, P (C.chart w) = L (baseCoordinates w)) :
    ∀ x ∈ W, axisCoordinates x ∈ C.chart.source ∧
      C.chart (axisCoordinates x) = L x ∧
      L x ∈ C.chart.target ∧ C.chart.symm (L x) = axisCoordinates x := by
  intro x hx
  obtain ⟨hm, hb, _, p, hp⟩ := axisSource C W s hs hsrc x hx
  have he : C.chart (axisCoordinates x) = L x := calc
    _ = Completion.surfaceMap d p := hp.symm
    _ = P (Completion.surfaceMap d p) := (hfix p).symm
    _ = P (C.chart (axisCoordinates x)) := congrArg P hp
    _ = L x := (hread _ hm).trans (congrArg L hb)
  refine ⟨hm, he, ?_⟩
  rw [← he]
  exact ⟨C.chart.map_source hm, C.chart.left_inv hm⟩

private theorem readBase (C : AdaptedNormalChart G)
    (W : Set (Model 2)) (s : ℝ)
    (P : Completion.Ambient d → Completion.Ambient d)
    (L : Model 2 → Completion.Ambient d)
    (hinj : InjOn L W)
    (hsrc : C.chart.source =
      {w | baseCoordinates w ∈ W ∧ normalRadius w < s / 2})
    (hread : ∀ w ∈ C.chart.source, P (C.chart w) = L (baseCoordinates w)) :
    ∀ y ∈ C.chart.target,
      baseCoordinates (C.chart.symm y) ∈ W ∧
      P y = L (baseCoordinates (C.chart.symm y)) ∧
      ∀ x ∈ W, P y = L x ↔ baseCoordinates (C.chart.symm y) = x := by
  intro y hy
  have hm := C.chart.map_target hy
  have he := hread _ hm
  rw [C.chart.right_inv hy] at he
  rw [hsrc, mem_ofPred_eq] at hm
  refine ⟨hm.1, he, ?_⟩
  intro x hx
  rw [he]
  exact ⟨fun h => hinj hm.1 hx h, congrArg L⟩

/-- A closed normal disk of any allowed radius has compact image in
the ambient space. No compactness of the base patch is needed. -/
private theorem diskImage (C : AdaptedNormalChart G)
    (W : Set (Model 2)) (s : ℝ)
    (P : Completion.Ambient d → Completion.Ambient d)
    (L : Model 2 → Completion.Ambient d)
    (hsrc : C.chart.source =
      {w | baseCoordinates w ∈ W ∧ normalRadius w < s / 2})
    (hbase : ∀ y ∈ C.chart.target, ∀ x ∈ W,
      P y = L x ↔ baseCoordinates (C.chart.symm y) = x)
    (x : Model 2) (hx : x ∈ W) (r : ℝ) (hr : r < s / 2) :
    let f := fun v : Model 2 => axisCoordinates x + normalInclusion v
    let B := Metric.closedBall (0 : Model 2) r
    MapsTo f B C.chart.source ∧
    IsCompact ((C.chart ∘ f) '' B) ∧
    (∀ y, y ∈ (C.chart ∘ f) '' B ↔
      y ∈ C.chart.target ∧ P y = L x ∧ normalRadius (C.chart.symm y) ≤ r) := by
  intro f B
  have hmaps : MapsTo f B C.chart.source := by
    intro v hv
    have hn : ‖v‖ ≤ r := by simpa [B, Metric.mem_closedBall] using hv
    obtain ⟨hb, he⟩ := planeCoordinates x v
    rw [hsrc, mem_ofPred_eq]
    change baseCoordinates (axisCoordinates x + normalInclusion v) ∈ W ∧
      normalRadius (axisCoordinates x + normalInclusion v) < s / 2
    rw [hb, he]
    exact ⟨hx, hn.trans_lt hr⟩
  have hc : Continuous f := continuous_const.add normalInclusion.continuous
  have hcompact : IsCompact B := isCompact_closedBall _ _
  refine ⟨hmaps, hcompact.image_of_continuousOn
    (C.chart.continuousOn.comp hc.continuousOn hmaps), ?_⟩
  intro y
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hm := hmaps hv
    have ht := C.chart.map_source hm
    have hn : ‖v‖ ≤ r := by simpa [B, Metric.mem_closedBall] using hv
    change C.chart (f v) ∈ C.chart.target ∧ P (C.chart (f v)) = L x ∧
      normalRadius (C.chart.symm (C.chart (f v))) ≤ r
    refine ⟨ht, (hbase _ ht x hx).mpr ?_, ?_⟩
    · rw [C.chart.left_inv hm]
      exact (planeCoordinates x v).1
    · rw [C.chart.left_inv hm]
      exact (planeCoordinates x v).2.trans_le hn
  · rintro ⟨ht, hp, hr'⟩
    let w := C.chart.symm y
    have hb : baseCoordinates w = x := (hbase _ ht x hx).mp hp
    have hn : ‖normalProjection w‖ ≤ r := (coordinateTests w).2.trans_le hr'
    refine ⟨normalProjection w, ?_, ?_⟩
    · simpa [B, Metric.mem_closedBall] using hn
    · have he : f (normalProjection w) = w := by
        change axisCoordinates x + normalInclusion (normalProjection w) = w
        rw [← hb, recoverCoordinates]
      rw [comp_apply, he]
      exact C.chart.right_inv ht

theorem theTubeProjectionFixesTheActualSurfaceAndReadsEachBase :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p) ∧
  range (Completion.surfaceMap d) ⊆ Ω ∧
  P '' Ω = range (Completion.surfaceMap d) ∧
  (∀ t, InjOn (L₀ t) (W t) ∧
    (∀ x ∈ W t, axisCoordinates x ∈ (D' t).chart.source ∧
      (D' t).chart (axisCoordinates x) = L₀ t x ∧
      L₀ t x ∈ (D' t).chart.target ∧
      (D' t).chart.symm (L₀ t x) = axisCoordinates x) ∧
    (∀ y ∈ (D' t).chart.target,
      baseCoordinates ((D' t).chart.symm y) ∈ W t ∧
      P y = L₀ t (baseCoordinates ((D' t).chart.symm y)) ∧
      (∀ x ∈ W t, P y = L₀ t x ↔ baseCoordinates ((D' t).chart.symm y) = x)) ∧
    P '' (D' t).chart.target = L₀ t '' W t ∧
    (D' t).chart.target ∩ range (Completion.surfaceMap d) = L₀ t '' W t) ∧
  (∀ t, ∀ x ∈ W t, ∀ r : ℝ, r < s / 2 →
    let f := fun v : Model 2 => axisCoordinates x + normalInclusion v
    let B := Metric.closedBall (0 : Model 2) r
    MapsTo f B (D' t).chart.source ∧
    IsCompact (((D' t).chart ∘ f) '' B) ∧
    (∀ y, y ∈ ((D' t).chart ∘ f) '' B ↔
      y ∈ (D' t).chart.target ∧ P y = L₀ t x ∧
      normalRadius ((D' t).chart.symm y) ≤ r)) ∧
  ∀ w : Model 4,
    axisCoordinates (baseCoordinates w) + normalInclusion (normalProjection w) = w ∧
    ‖normalProjection w‖ = normalRadius w ∧
    ∀ v : Model 2,
      baseCoordinates (axisCoordinates (baseCoordinates w) + normalInclusion v) =
        baseCoordinates w ∧
      normalRadius (axisCoordinates (baseCoordinates w) + normalInclusion v) = ‖v‖ := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro M D' W s P O L₀ Ω hs hW hid hL hsrc hread
  have hfix := fixesSurface D' W s P O L₀ hs (fun t => (hW t).1) hid hL hsrc hread
  have hinj (t : Completion.Surface d) :=
    baseInjective G t (W t) (L₀ t) (hW t).2 (hL t)
  have haxis (t : Completion.Surface d) :=
    identifyAxis (D' t) (W t) s P (L₀ t) hs hfix (hsrc t)
      (fun w hw => (hread t w hw).1)
  have hbase (t : Completion.Surface d) :=
    readBase (D' t) (W t) s P (L₀ t) (hinj t) (hsrc t)
      (fun w hw => (hread t w hw).1)
  have hsurf : range (Completion.surfaceMap d) ⊆ Ω := by
    rintro _ ⟨p, rfl⟩
    have ht := (haxis p _ (hW p).1).2.2.1
    rw [hL p, comp_apply, (surfaceChart d p).right_inv (surfaceChart_spec d p).2.1] at ht
    exact mem_iUnion.mpr ⟨p, ht⟩
  have hproject (t : Completion.Surface d) :
      P '' (D' t).chart.target = L₀ t '' W t := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hw, he, _⟩ := hbase t y hy
      exact ⟨_, hw, he.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      have ht := (haxis t x hx).2.2.1
      refine ⟨_, ht, ?_⟩
      rw [hL t, comp_apply, hfix]
  refine ⟨hfix, hsurf, ?_, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨t, ht⟩ := mem_iUnion.mp hy
      have he := (hbase t y ht).2.1
      rw [hL t, comp_apply] at he
      exact ⟨_, he.symm⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, hsurf ⟨p, rfl⟩, hfix p⟩
  · intro t
    refine ⟨hinj t, haxis t, hbase t, hproject t, ?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨ht, p, rfl⟩
      rw [← hproject t]
      exact ⟨_, ht, hfix p⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(haxis t x hx).2.2.1, ?_⟩
      rw [hL t, comp_apply]
      exact mem_range_self _
  · intro t
    exact diskImage (D' t) (W t) s P (L₀ t) (hsrc t)
      (fun y hy => (hbase t y hy).2.2)
  · intro w
    exact ⟨recoverCoordinates w, (coordinateTests w).2,
      fun v => planeCoordinates (baseCoordinates w) v⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p) ∧
  range (Completion.surfaceMap d) ⊆ Ω ∧
  P '' Ω = range (Completion.surfaceMap d) ∧
  (∀ t, InjOn (L₀ t) (W t) ∧
    (∀ x ∈ W t, axisCoordinates x ∈ (D' t).chart.source ∧
      (D' t).chart (axisCoordinates x) = L₀ t x ∧
      L₀ t x ∈ (D' t).chart.target ∧
      (D' t).chart.symm (L₀ t x) = axisCoordinates x) ∧
    (∀ y ∈ (D' t).chart.target,
      baseCoordinates ((D' t).chart.symm y) ∈ W t ∧
      P y = L₀ t (baseCoordinates ((D' t).chart.symm y)) ∧
      (∀ x ∈ W t, P y = L₀ t x ↔ baseCoordinates ((D' t).chart.symm y) = x)) ∧
    P '' (D' t).chart.target = L₀ t '' W t ∧
    (D' t).chart.target ∩ range (Completion.surfaceMap d) = L₀ t '' W t) ∧
  (∀ t, ∀ x ∈ W t, ∀ r : ℝ, r < s / 2 →
    let f := fun v : Model 2 => axisCoordinates x + normalInclusion v
    let B := Metric.closedBall (0 : Model 2) r
    MapsTo f B (D' t).chart.source ∧
    IsCompact (((D' t).chart ∘ f) '' B) ∧
    (∀ y, y ∈ ((D' t).chart ∘ f) '' B ↔
      y ∈ (D' t).chart.target ∧ P y = L₀ t x ∧
      normalRadius ((D' t).chart.symm y) ≤ r)) ∧
  ∀ w : Model 4,
    axisCoordinates (baseCoordinates w) + normalInclusion (normalProjection w) = w ∧
    ‖normalProjection w‖ = normalRadius w ∧
    ∀ v : Model 2,
      baseCoordinates (axisCoordinates (baseCoordinates w) + normalInclusion v) =
        baseCoordinates w ∧
      normalRadius (axisCoordinates (baseCoordinates w) + normalInclusion v) = ‖v‖ := theTubeProjectionFixesTheActualSurfaceAndReadsEachBase

end KnotHolonomy.ProofExecution20261113.OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase
