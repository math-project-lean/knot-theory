import KnotHolonomy.ProofExecution20261113.OriginalFirstTubeDomainsRecoverExactlyTheProperSourcePatches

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
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open CompletionOrientedNormalFrame
open ASDGeometry

open OriginalCountableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers

open OriginalFirstTubeDomainsRecoverExactlyTheProperSourcePatches
open OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFirstTubeIndicesProjectOntoTheSameOpenCoreCover

/-- Recover coverage of the whole completed surface, including both ends,
from the already selected embedded first patches. -/
private theorem recoverCover
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (j : A → X) (hj : Continuous j) (f : X → Y) (hf : Injective f)
    (T : ℕ → Set X) (V : ℕ → Set Y)
    (ho : ∀ n, IsOpen (T n))
    (he : ∀ n, V n = f '' T n)
    (hv : (⋃ n, disjointed V n) = range f) :
    (⋃ n, T n) = univ ∧
    (∀ n, IsOpen (j ⁻¹' T n)) ∧
    (⋃ n, j ⁻¹' T n) = univ ∧
    (∀ n, f ⁻¹' disjointed V n = disjointed T n) ∧
    (∀ n, (f ∘ j) ⁻¹' disjointed V n = j ⁻¹' disjointed T n) := by
  have hmem (x : X) (n : ℕ) : f x ∈ V n ↔ x ∈ T n := by
    rw [he n]
    constructor
    · rintro ⟨y, hy, h⟩
      exact hf h ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hall : (⋃ n, T n) = univ := by
    apply Set.Subset.antisymm (subset_univ _)
    intro x _
    have hfx : f x ∈ ⋃ n, disjointed V n := by
      rw [hv]
      exact ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hfx
    exact mem_iUnion.mpr ⟨n, (hmem x n).mp (disjointed_subset V n hn)⟩
  have hfirst (n : ℕ) : f ⁻¹' disjointed V n = disjointed T n := by
    ext x
    simp only [mem_preimage, disjointed_eq_inter_compl, mem_inter_iff,
      mem_iInter, mem_compl_iff, hmem]
  refine ⟨hall, fun n => (ho n).preimage hj, ?_, hfirst, ?_⟩
  · rw [← preimage_iUnion, hall, preimage_univ]
  · intro n
    rw [preimage_comp, hfirst]

/-- The physical core embedding detects both signs of the trace test.
The negative test is relative to the first domain, not to the full chart. -/
private theorem splitBase
    {A X Y Z : Type*} (j : A → X) (f : X → Y) (hf : Injective f)
    (χ : Z → X) (L : Z → Y) (hL : L = f ∘ χ)
    (D : Set Z) (V : Set Y) (hV : L '' D = V) :
    let E := range (f ∘ j)
    let B := D ∩ χ ⁻¹' range j
    let B' := D ∩ χ ⁻¹' (range j)ᶜ
    (∀ x, L x ∈ E ↔ χ x ∈ range j) ∧
    B = D ∩ L ⁻¹' E ∧
    B' = D ∩ L ⁻¹' Eᶜ ∧
    L '' B = V ∩ E ∧
    L '' B' = V ∩ Eᶜ ∧
    Disjoint B B' ∧ B ∪ B' = D := by
  intro E B B'
  have htest (x : Z) : L x ∈ E ↔ χ x ∈ range j := by
    rw [hL]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, hf hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, congrArg f hp⟩
  have hin : B = D ∩ L ⁻¹' E := by
    ext x
    exact and_congr_right fun _ => (htest x).symm
  have hout : B' = D ∩ L ⁻¹' Eᶜ := by
    ext x
    exact and_congr_right fun _ => (not_congr (htest x)).symm
  have imageCut (S : Set Y) : L '' (D ∩ L ⁻¹' S) = V ∩ S := by
    rw [← hV]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hy⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  refine ⟨htest, hin, hout, ?_, ?_, ?_, ?_⟩
  · rw [hin, imageCut]
  · rw [hout, imageCut]
  · exact Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
  · ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hx
      by_cases h : χ x ∈ range j
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩

/-- Identify the projected part of a tube piece by a unique proper
source point. This works even when the corresponding patch is empty. -/
private theorem projectedCore
    {A Y : Type*} (b : A → Y) (hb : Injective b) (P : Y → Y)
    (Ω J V : Set Y) (C : Set A)
    (hJ : J = Ω ∩ P ⁻¹' V) (hC : C = b ⁻¹' V) :
    b '' C = V ∩ range b ∧
    J ∩ P ⁻¹' range b = Ω ∩ P ⁻¹' (b '' C) ∧
    ∀ y ∈ J, P y ∈ range b ↔ ∃! p, p ∈ C ∧ b p = P y := by
  have him : b '' C = V ∩ range b := by
    rw [hC]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, p, rfl⟩
    · rintro ⟨hp, p, rfl⟩
      exact ⟨p, hp, rfl⟩
  refine ⟨him, ?_, ?_⟩
  · rw [him, hJ, preimage_inter, inter_assoc]
  · intro y hy
    rw [hJ] at hy
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ⟨?_, hp⟩, ?_⟩
      · rw [hC]
        change b p ∈ V
        rw [hp]
        exact hy.2
      · intro p' hp'
        exact hb (hp'.2.trans hp.symm)
    · rintro ⟨p, hp, _⟩
      exact ⟨p, hp.2⟩

theorem theFirstTubeIndicesProjectOntoTheSameOpenCoreCover :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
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
    let χ := fun n => surfaceChart d (e n)
    let T := fun n => χ n '' W (e n)
    let J := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let j := Completion.surfaceCore d
    let b := Completion.surfaceMap d ∘ j
    let U := fun n => j ⁻¹' T n
    let C := disjointed U
    let θ := fun n => (χ n).symm ∘ j
    let B := fun n => D n ∩ χ n ⁻¹' range j
    let B' := fun n => D n ∩ χ n ⁻¹' (range j)ᶜ
    (∀ n, IsOpen (T n)) ∧ (⋃ n, T n) = univ ∧
    (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = univ ∧
    (⋃ n, disjointed J n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    range (Completion.surfaceMap d) ⊆ Ω ∧
    (∀ n, MeasurableSet (C n)) ∧
    Pairwise (fun i k => Disjoint (C i) (C k)) ∧
    (⋃ n, C n) = univ ∧
    (∀ p, ∃! n, p ∈ C n) ∧
    (∀ n,
      C n = j ⁻¹' disjointed T n ∧
      C n = b ⁻¹' disjointed V n ∧
      C n ⊆ goodCorePatch d (e n) ∧
      MeasurableSet (D n) ∧ MeasurableSet (B n) ∧ MeasurableSet (B' n) ∧
      D n ⊆ W (e n) ∧
      χ n '' D n = disjointed T n ∧
      L₀ (e n) '' D n = disjointed V n ∧
      θ n '' C n = B n ∧
      χ n '' B n = j '' C n ∧
      InjOn (θ n) (C n) ∧
      (∀ p ∈ C n, θ n p ∈ B n ∧ χ n (θ n p) = j p) ∧
      (∀ p ∈ C n, L₀ (e n) (θ n p) = b p) ∧
      (∀ x, L₀ (e n) x ∈ range b ↔ χ n x ∈ range j) ∧
      B n = D n ∩ L₀ (e n) ⁻¹' range b ∧
      B' n = D n ∩ L₀ (e n) ⁻¹' (range b)ᶜ ∧
      L₀ (e n) '' B n = disjointed V n ∩ range b ∧
      L₀ (e n) '' B' n = disjointed V n ∩ (range b)ᶜ ∧
      Disjoint (B n) (B' n) ∧ B n ∪ B' n = D n ∧
      disjointed J n = Ω ∩ P ⁻¹' disjointed V n ∧
      P '' disjointed J n = disjointed V n ∧
      disjointed J n ∩ range (Completion.surfaceMap d) = disjointed V n ∧
      b '' C n = disjointed V n ∩ range b ∧
      disjointed J n ∩ P ⁻¹' range b = Ω ∩ P ⁻¹' (b '' C n) ∧
      (∀ y ∈ disjointed J n, P y ∈ range b ↔ ∃! p, p ∈ C n ∧ b p = P y) ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed J n ↔ baseCoordinates z ∈ D n) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  dsimp only
  intro D' W s P O L₀ hs hopen hW hid hL hsrc hread
  obtain ⟨e, hJ, hV, hfirst, hm, hd, hc, hu, _, _, hpieces⟩ :=
    firstTubeDomainsRecoverExactlyTheProperSourcePatches
      d D' W s P O L₀ hs hopen hW hid hL hsrc hread
  let M := Completion.Ambient d
  let Ω := ⋃ t, (D' t).chart.target
  let χ := fun n => surfaceChart d (e n)
  let T := fun n => χ n '' W (e n)
  let J := fun n => (D' (e n)).chart.target
  let V := fun n => L₀ (e n) '' W (e n)
  let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
  let j := Completion.surfaceCore d
  let b := Completion.surfaceMap d ∘ j
  let U := fun n => j ⁻¹' T n
  let C := disjointed U
  have hj : Continuous j := G.surfaceCore_smooth.continuous
  have hf := G.surfaceEmbedding.isEmbedding.injective
  have hb : Injective b :=
    hf.comp (CompletionSeamTopology.completion_core_embeddings d).2.1.injective
  have ho (n : ℕ) : IsOpen (T n) :=
    (χ n).isOpen_image_of_subset_source (hopen (e n)) (hW (e n)).2
  have he (n : ℕ) : V n = Completion.surfaceMap d '' T n := by
    change L₀ (e n) '' W (e n) = _
    exact (congrArg (fun f : Model 2 → M => f '' W (e n)) (hL (e n))).trans
      (image_comp (Completion.surfaceMap d) (χ n) (W (e n)))
  obtain ⟨hcov, hop, hall, _, hpre⟩ :=
    recoverCover j hj (Completion.surfaceMap d) hf T V ho he hV
  obtain ⟨_, _, _, hseq⟩ :=
    everyTubeChartContainsExactlyTheFibersAboveItsBase
      G D' W s P O L₀ hs hW hid hL hsrc hread
  obtain ⟨hproj, hpush, htrace, _, _⟩ := hseq e
  have hsurf : range (Completion.surfaceMap d) ⊆ Ω := by
    intro y hy
    have hy' : y ∈ ⋃ n, disjointed V n := by
      rw [show (⋃ n, disjointed V n) = range (Completion.surfaceMap d) from hV]
      exact hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy'
    have htr : disjointed J n ∩ range (Completion.surfaceMap d) = disjointed V n :=
      htrace n
    rw [← htr] at hn
    exact mem_iUnion.mpr ⟨e n, disjointed_subset J n hn.1⟩
  have hC (n : ℕ) : C n = j ⁻¹' disjointed T n := (hfirst n).symm
  have hfun : C = fun n => j ⁻¹' disjointed T n := funext hC
  refine ⟨e, ho, hcov, hop, hall, hJ, hV, hsurf, ?_, ?_, ?_, ?_, ?_⟩
  · change ∀ n, MeasurableSet (C n)
    rw [hfun]
    exact hm
  · change Pairwise (fun i k => Disjoint (C i) (C k))
    rw [hfun]
    exact hd
  · change (⋃ n, C n) = univ
    rw [hfun]
    exact hc
  · change ∀ p, ∃! n, p ∈ C n
    rw [hfun]
    exact hu
  intro n
  obtain ⟨hpatch, hD, hB, hw, ht, hv, hθ, hχ, _, hout, hi, _, hfor,
    _, _, hval, _, _, hz⟩ := hpieces n
  have hCb : C n = b ⁻¹' disjointed V n := (hC n).trans (hpre n).symm
  obtain ⟨htest, hin, hcompl, him, him', hdis, hun⟩ :=
    splitBase j (Completion.surfaceMap d) hf (χ n) (L₀ (e n)) (hL (e n))
      (D n) (disjointed V n) hv
  obtain ⟨himage, hpart, hone⟩ :=
    projectedCore b hb P Ω (disjointed J n) (disjointed V n) (C n) (hproj n) hCb
  refine ⟨hC n, hCb, ?_, hD, hB, hout, hw, ht, hv, ?_, ?_, ?_, ?_, ?_,
    htest, hin, hcompl, him, him', hdis, hun, hproj n, hpush n, htrace n,
    himage, hpart, hone, hz⟩
  · change C n ⊆ goodCorePatch d (e n)
    rw [hC]
    exact hpatch
  · change ((χ n).symm ∘ j) '' C n = D n ∩ χ n ⁻¹' range j
    rw [hC]
    exact hθ
  · change χ n '' (D n ∩ χ n ⁻¹' range j) = j '' C n
    rw [hC]
    exact hχ
  · change InjOn ((χ n).symm ∘ j) (C n)
    rw [hC]
    exact hi
  · intro p hp
    change p ∈ C n at hp
    rw [hC n] at hp
    exact hfor p hp
  · intro p hp
    change p ∈ C n at hp
    rw [hC n] at hp
    exact hval p hp

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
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
    let χ := fun n => surfaceChart d (e n)
    let T := fun n => χ n '' W (e n)
    let J := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let j := Completion.surfaceCore d
    let b := Completion.surfaceMap d ∘ j
    let U := fun n => j ⁻¹' T n
    let C := disjointed U
    let θ := fun n => (χ n).symm ∘ j
    let B := fun n => D n ∩ χ n ⁻¹' range j
    let B' := fun n => D n ∩ χ n ⁻¹' (range j)ᶜ
    (∀ n, IsOpen (T n)) ∧ (⋃ n, T n) = univ ∧
    (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = univ ∧
    (⋃ n, disjointed J n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    range (Completion.surfaceMap d) ⊆ Ω ∧
    (∀ n, MeasurableSet (C n)) ∧
    Pairwise (fun i k => Disjoint (C i) (C k)) ∧
    (⋃ n, C n) = univ ∧
    (∀ p, ∃! n, p ∈ C n) ∧
    (∀ n,
      C n = j ⁻¹' disjointed T n ∧
      C n = b ⁻¹' disjointed V n ∧
      C n ⊆ goodCorePatch d (e n) ∧
      MeasurableSet (D n) ∧ MeasurableSet (B n) ∧ MeasurableSet (B' n) ∧
      D n ⊆ W (e n) ∧
      χ n '' D n = disjointed T n ∧
      L₀ (e n) '' D n = disjointed V n ∧
      θ n '' C n = B n ∧
      χ n '' B n = j '' C n ∧
      InjOn (θ n) (C n) ∧
      (∀ p ∈ C n, θ n p ∈ B n ∧ χ n (θ n p) = j p) ∧
      (∀ p ∈ C n, L₀ (e n) (θ n p) = b p) ∧
      (∀ x, L₀ (e n) x ∈ range b ↔ χ n x ∈ range j) ∧
      B n = D n ∩ L₀ (e n) ⁻¹' range b ∧
      B' n = D n ∩ L₀ (e n) ⁻¹' (range b)ᶜ ∧
      L₀ (e n) '' B n = disjointed V n ∩ range b ∧
      L₀ (e n) '' B' n = disjointed V n ∩ (range b)ᶜ ∧
      Disjoint (B n) (B' n) ∧ B n ∪ B' n = D n ∧
      disjointed J n = Ω ∩ P ⁻¹' disjointed V n ∧
      P '' disjointed J n = disjointed V n ∧
      disjointed J n ∩ range (Completion.surfaceMap d) = disjointed V n ∧
      b '' C n = disjointed V n ∩ range b ∧
      disjointed J n ∩ P ⁻¹' range b = Ω ∩ P ⁻¹' (b '' C n) ∧
      (∀ y ∈ disjointed J n, P y ∈ range b ↔ ∃! p, p ∈ C n ∧ b p = P y) ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed J n ↔ baseCoordinates z ∈ D n) := theFirstTubeIndicesProjectOntoTheSameOpenCoreCover

end KnotHolonomy.ProofExecution20261113.OriginalTheFirstTubeIndicesProjectOntoTheSameOpenCoreCover
