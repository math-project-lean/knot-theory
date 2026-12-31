import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import KnotHolonomy.ProofExecution20261113.OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase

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

open scoped Classical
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

open OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers

variable {K : Representative} {d : ImmersedDisk K}

/-- Choose indices on the surface itself. Repetitions accommodate finite
subcovers. A point at time zero supplies an index even before the choice. -/
private theorem chooseSurfacePatches
    (G : Completion.Geometry d)
    (W : Completion.Surface d → Set (Model 2))
    (ho : ∀ a, IsOpen (W a))
    (hw : ∀ a, (surfaceChart d a).symm a ∈ W a ∧ W a ⊆ (surfaceChart d a).source) :
    ∃ e : ℕ → Completion.Surface d,
      (∀ n, IsOpen (surfaceChart d (e n) '' W (e n))) ∧
      (⋃ n, surfaceChart d (e n) '' W (e n)) = univ := by
  let _ := G.surfaceSecondCountable
  let _ : Nonempty (Completion.Surface d) :=
    ⟨Completion.surfaceEnd d (Completion.outerSourceBoundary d 1, Completion.endTimeZero)⟩
  let A := fun a => surfaceChart d a '' W a
  have hop (a : Completion.Surface d) : IsOpen (A a) :=
    (surfaceChart d a).isOpen_image_of_subset_source (ho a) (hw a).2
  have hcov : univ ⊆ ⋃ a, A a := by
    intro a _
    refine mem_iUnion.mpr ⟨a, (surfaceChart d a).symm a, (hw a).1, ?_⟩
    exact (surfaceChart d a).right_inv (surfaceChart_spec d a).2.1
  obtain ⟨e, he⟩ := isLindelof_univ.indexed_countable_subcover A hop hcov
  exact ⟨e, fun n => hop (e n), Set.Subset.antisymm (subset_univ _) he⟩

/-- An embedding of the base does not introduce new overlaps. Both direct
and inverse images commute with the choice of the least index. -/
private theorem embeddedPatches
    {X Y : Type*} (f : X → Y) (hf : Injective f)
    (T : ℕ → Set X) (V : ℕ → Set Y)
    (hv : ∀ n, V n = f '' T n)
    (hc : (⋃ n, T n) = univ) :
    (⋃ n, V n) = range f ∧
    (⋃ n, disjointed V n) = range f ∧
    (∀ n, f ⁻¹' disjointed V n = disjointed T n) ∧
    (∀ n, f '' disjointed T n = disjointed V n) := by
  have hmem (x : X) (n : ℕ) : f x ∈ V n ↔ x ∈ T n := by
    rw [hv n]
    constructor
    · rintro ⟨y, hy, he⟩
      exact hf he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hp (n : ℕ) : f ⁻¹' disjointed V n = disjointed T n := by
    ext x
    simp only [mem_preimage, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter,
      mem_compl_iff, hmem]
  have hi (n : ℕ) : f '' disjointed T n = disjointed V n := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hp n] at hx
      exact hx
    · intro y hy
      have h := disjointed_subset V n hy
      rw [hv n] at h
      obtain ⟨x, _, rfl⟩ := h
      exact ⟨x, by rw [← hp n]; exact hy, rfl⟩
  have hu : (⋃ n, V n) = range f := by
    calc
      _ = ⋃ n, f '' T n := iUnion_congr hv
      _ = f '' (⋃ n, T n) := image_iUnion.symm
      _ = _ := by rw [hc, image_univ]
  exact ⟨hu, by rw [iUnion_disjointed, hu], hp, hi⟩

/-- Only a relative preimage is used. The chart need not be continuous
outside its domain, and the ambient surface image need not be open. -/
private theorem measurableFirstDomain
    {X : Type*} [TopologicalSpace X]
    (χ : OpenPartialHomeomorph (Model 2) X)
    (W : Set (Model 2)) (ho : IsOpen W) (hs : W ⊆ χ.source)
    (T : ℕ → Set X) (ht : ∀ i, IsOpen (T i)) (n : ℕ) :
    MeasurableSet (W ∩ χ ⁻¹' disjointed T n) := by
  let A := fun i => W ∩ χ ⁻¹' T i
  have ha (i : ℕ) : IsOpen (A i) :=
    (χ.continuousOn.mono hs).isOpen_inter_preimage ho (ht i)
  have he : W ∩ χ ⁻¹' disjointed T n = disjointed A n := by
    ext x
    by_cases h : x ∈ W
    · simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_preimage,
        mem_iInter, mem_compl_iff, A, h, true_and]
    · have hn : x ∉ A n := fun hx => h hx.1
      exact iff_of_false (fun hx => h hx.1) (fun hx => hn (disjointed_subset A n hx))
  rw [he]
  exact MeasurableSet.disjointed (fun i => (ha i).measurableSet) n

/-- The first base domain has exact forward and inverse parametrizations.
In particular the corrected domain is usable for change of variables. -/
private theorem firstDomainImages
    {X Y : Type*} [TopologicalSpace X]
    (χ : OpenPartialHomeomorph (Model 2) X)
    (W : Set (Model 2)) (hs : W ⊆ χ.source)
    (f : X → Y) (hf : Injective f)
    (L : Model 2 → Y) (hl : L = f ∘ χ)
    (T : Set X) (V : Set Y)
    (ht : T ⊆ χ '' W) (hp : f ⁻¹' V = T) (hi : f '' T = V) :
    let B := W ∩ L ⁻¹' V
    B ⊆ W ∧
    B = W ∩ χ ⁻¹' T ∧
    χ '' B = T ∧
    L '' B = V ∧
    InjOn L B ∧
    χ.symm '' T = B := by
  intro B
  have hbw : B ⊆ W := inter_subset_left
  have he : B = W ∩ χ ⁻¹' T := by
    change W ∩ L ⁻¹' V = _
    rw [hl, ← hp, preimage_comp]
  have him : χ '' B = T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [he] at hx
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := ht hy
      exact ⟨x, by rw [he]; exact ⟨hx, hy⟩, rfl⟩
  have hlim : L '' B = V := by
    rw [hl, image_comp, him, hi]
  have hinj : InjOn L B := by
    intro x hx y hy h
    rw [hl, comp_apply, comp_apply] at h
    exact χ.injOn (hs (hbw hx)) (hs (hbw hy)) (hf h)
  refine ⟨hbw, he, him, hlim, hinj, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [← him] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [χ.left_inv (hs (hbw hx))]
  · intro x hx
    refine ⟨χ x, ?_, χ.left_inv (hs (hbw hx))⟩
    rw [← him]
    exact ⟨x, hx, rfl⟩

/-- For integration over the base the chart index and the parameter
in that chart must both be unique, also for repeated indices. -/
private theorem uniqueParameters
    {X Y : Type*}
    (A : Set Y) (V : ℕ → Set Y)
    (B : ℕ → Set X) (L : ℕ → X → Y)
    (hc : (⋃ n, disjointed V n) = A)
    (himage : ∀ n, L n '' B n = disjointed V n)
    (hinj : ∀ n, InjOn (L n) (B n)) :
    ∀ y ∈ A, ∃! n, ∃! x, x ∈ B n ∧ L n x = y := by
  intro y hy
  rw [← hc] at hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  have hny := hn
  rw [← himage n] at hny
  obtain ⟨x, hx, he⟩ := hny
  refine ⟨n, ⟨x, ⟨hx, he⟩, ?_⟩, ?_⟩
  · intro z hz
    exact hinj n hz.1 hx (hz.2.trans he.symm)
  · intro j hj
    obtain ⟨z, hz, _⟩ := hj
    have hjy : y ∈ disjointed V j := by
      rw [← himage j]
      exact ⟨z, hz.1, hz.2⟩
    by_contra h
    exact Set.disjoint_left.mp (disjoint_disjointed V h) hjy hn

theorem countableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, IsOpen (W t)) →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  ∃ e : ℕ → Completion.Surface d,
    let T := fun n => surfaceChart d (e n) '' W (e n)
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let B := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    (∀ n, IsOpen (T n)) ∧
    (⋃ n, T n) = univ ∧
    (⋃ n, U n) = Ω ∧
    (⋃ n, V n) = range (Completion.surfaceMap d) ∧
    (⋃ n, disjointed T n) = univ ∧
    (⋃ n, disjointed U n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    Pairwise (fun i j => Disjoint (disjointed T i) (disjointed T j)) ∧
    Pairwise (fun i j => Disjoint (disjointed U i) (disjointed U j)) ∧
    Pairwise (fun i j => Disjoint (disjointed V i) (disjointed V j)) ∧
    (∀ n, disjointed U n = Ω ∩ P ⁻¹' disjointed V n) ∧
    (∀ n, P '' disjointed U n = disjointed V n) ∧
    (∀ n, disjointed U n ∩ range (Completion.surfaceMap d) = disjointed V n) ∧
    (∀ n, ∀ w ∈ (D' (e n)).chart.source,
      (D' (e n)).chart w ∈ disjointed U n ↔
      L₀ (e n) (baseCoordinates w) ∈ disjointed V n) ∧
    (∀ n, Completion.surfaceMap d ⁻¹' disjointed V n = disjointed T n) ∧
    (∀ n, Completion.surfaceMap d '' disjointed T n = disjointed V n) ∧
    (∀ n, MeasurableSet (B n)) ∧
    (∀ y ∈ range (Completion.surfaceMap d), ∃! n, ∃! x, x ∈ B n ∧ L₀ (e n) x = y) ∧
    (∀ y : Completion.Surface d, ∃! n, ∃! x, x ∈ B n ∧ surfaceChart d (e n) x = y) ∧
    ∀ n, B n ⊆ W (e n) ∧
      B n = W (e n) ∩ surfaceChart d (e n) ⁻¹' disjointed T n ∧
      surfaceChart d (e n) '' B n = disjointed T n ∧
      L₀ (e n) '' B n = disjointed V n ∧
      InjOn (L₀ (e n)) (B n) ∧
      (surfaceChart d (e n)).symm '' disjointed T n = B n ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed U n ↔ baseCoordinates z ∈ B n := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  intro M D' W s P O L₀ Ω hs hopen hW hid hL hsrc hread
  obtain ⟨e, htop, ht⟩ := chooseSurfacePatches G W hopen hW
  let T := fun n => surfaceChart d (e n) '' W (e n)
  let U := fun n => (D' (e n)).chart.target
  let V := fun n => L₀ (e n) '' W (e n)
  let B := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
  have hv (n : ℕ) : V n = Completion.surfaceMap d '' T n := by
    change L₀ (e n) '' W (e n) = _
    exact (congrArg (fun f : Model 2 → M => f '' W (e n)) (hL (e n))).trans
      (image_comp (Completion.surfaceMap d) (surfaceChart d (e n)) (W (e n)))
  have hf := G.surfaceEmbedding.isEmbedding.injective
  obtain ⟨hvcover, hvfirst, hpre, him⟩ :=
    embeddedPatches (Completion.surfaceMap d) hf T V hv ht
  obtain ⟨_, _, _, hseq⟩ :=
    everyTubeChartContainsExactlyTheFibersAboveItsBase
      G D' W s P O L₀ hs hW hid hL hsrc hread
  obtain ⟨hproj, hpush, htrace, hreadFirst, hcover⟩ := hseq e
  have hufirst : (⋃ n, disjointed U n) = Ω := hcover.mpr hvfirst
  have hucover : (⋃ n, U n) = Ω :=
    (iUnion_disjointed (f := U)).symm.trans hufirst
  have htfirst : (⋃ n, disjointed T n) = univ := by
    rw [iUnion_disjointed]
    exact ht
  have hbase (n : ℕ) :
      B n ⊆ W (e n) ∧
      B n = W (e n) ∩ surfaceChart d (e n) ⁻¹' disjointed T n ∧
      surfaceChart d (e n) '' B n = disjointed T n ∧
      L₀ (e n) '' B n = disjointed V n ∧
      InjOn (L₀ (e n)) (B n) ∧
      (surfaceChart d (e n)).symm '' disjointed T n = B n :=
    firstDomainImages (surfaceChart d (e n)) (W (e n)) (hW (e n)).2
      (Completion.surfaceMap d) hf (L₀ (e n)) (hL (e n))
      (disjointed T n) (disjointed V n) (disjointed_subset T n) (hpre n) (him n)
  have hmeas (n : ℕ) : MeasurableSet (B n) := by
    rw [(hbase n).2.1]
    exact measurableFirstDomain (surfaceChart d (e n)) (W (e n))
      (hopen (e n)) (hW (e n)).2 T htop n
  refine ⟨e, htop, ht, hucover, hvcover, htfirst, hufirst, hvfirst,
    disjoint_disjointed T, disjoint_disjointed U, disjoint_disjointed V,
    hproj, hpush, htrace, hreadFirst, hpre, him, hmeas, ?_, ?_, ?_⟩
  · exact uniqueParameters _ V B (fun n => L₀ (e n)) hvfirst
      (fun i => (hbase i).2.2.2.1) (fun i => (hbase i).2.2.2.2.1)
  · intro y
    have hinj (i : ℕ) : InjOn (surfaceChart d (e i)) (B i) :=
      (surfaceChart d (e i)).injOn.mono ((hbase i).1.trans (hW (e i)).2)
    exact uniqueParameters univ T B (fun n => surfaceChart d (e n)) htfirst
      (fun i => (hbase i).2.2.1) hinj y (mem_univ y)
  intro n
  obtain ⟨hb, he, himT, himV, hinj, hinv⟩ := hbase n
  refine ⟨hb, he, himT, himV, hinj, hinv, ?_⟩
  intro z hz
  have hw : baseCoordinates z ∈ W (e n) := by
    rw [hsrc (e n)] at hz
    exact hz.1
  have hfirst :
      (D' (e n)).chart z ∈ disjointed U n ↔
        L₀ (e n) (baseCoordinates z) ∈ disjointed V n :=
    hreadFirst n z hz
  constructor
  · intro h
    exact ⟨hw, hfirst.mp h⟩
  · intro h
    exact hfirst.mpr h.2

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, IsOpen (W t)) →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  ∃ e : ℕ → Completion.Surface d,
    let T := fun n => surfaceChart d (e n) '' W (e n)
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let B := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    (∀ n, IsOpen (T n)) ∧
    (⋃ n, T n) = univ ∧
    (⋃ n, U n) = Ω ∧
    (⋃ n, V n) = range (Completion.surfaceMap d) ∧
    (⋃ n, disjointed T n) = univ ∧
    (⋃ n, disjointed U n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    Pairwise (fun i j => Disjoint (disjointed T i) (disjointed T j)) ∧
    Pairwise (fun i j => Disjoint (disjointed U i) (disjointed U j)) ∧
    Pairwise (fun i j => Disjoint (disjointed V i) (disjointed V j)) ∧
    (∀ n, disjointed U n = Ω ∩ P ⁻¹' disjointed V n) ∧
    (∀ n, P '' disjointed U n = disjointed V n) ∧
    (∀ n, disjointed U n ∩ range (Completion.surfaceMap d) = disjointed V n) ∧
    (∀ n, ∀ w ∈ (D' (e n)).chart.source,
      (D' (e n)).chart w ∈ disjointed U n ↔
      L₀ (e n) (baseCoordinates w) ∈ disjointed V n) ∧
    (∀ n, Completion.surfaceMap d ⁻¹' disjointed V n = disjointed T n) ∧
    (∀ n, Completion.surfaceMap d '' disjointed T n = disjointed V n) ∧
    (∀ n, MeasurableSet (B n)) ∧
    (∀ y ∈ range (Completion.surfaceMap d), ∃! n, ∃! x, x ∈ B n ∧ L₀ (e n) x = y) ∧
    (∀ y : Completion.Surface d, ∃! n, ∃! x, x ∈ B n ∧ surfaceChart d (e n) x = y) ∧
    ∀ n, B n ⊆ W (e n) ∧
      B n = W (e n) ∩ surfaceChart d (e n) ⁻¹' disjointed T n ∧
      surfaceChart d (e n) '' B n = disjointed T n ∧
      L₀ (e n) '' B n = disjointed V n ∧
      InjOn (L₀ (e n)) (B n) ∧
      (surfaceChart d (e n)).symm '' disjointed T n = B n ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed U n ↔ baseCoordinates z ∈ B n := countableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers

end KnotHolonomy.ProofExecution20261113.OriginalCountableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers
