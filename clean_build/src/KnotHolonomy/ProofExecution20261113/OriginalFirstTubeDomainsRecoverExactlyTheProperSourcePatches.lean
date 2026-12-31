import KnotHolonomy.ProofExecution20261113.OriginalCountableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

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

namespace KnotHolonomy.ProofExecution20261113.OriginalFirstTubeDomainsRecoverExactlyTheProperSourcePatches

-- First membership commutes with restriction even at the boundary of the core.
-- No measurable structure on the completed surface is needed here.
private theorem pullFirstCover
    {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] (ι : X → Y) (hi : Continuous ι)
    (T : ℕ → Set Y) (ho : ∀ n, IsOpen (T n)) (hu : (⋃ n, T n) = univ) :
    let C := fun n => ι ⁻¹' disjointed T n
    (∀ n, C n = disjointed (fun i => ι ⁻¹' T i) n) ∧
    (∀ n, MeasurableSet (C n)) ∧
    Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (⋃ n, C n) = univ ∧
    (∀ p, ∃! n, p ∈ C n) ∧
    (∀ n, ι '' C n = disjointed T n ∩ range ι) ∧
    (∀ n p, p ∈ C n ↔ ι p ∈ T n ∧ ∀ i < n, ι p ∉ T i) := by
  let A := fun i => ι ⁻¹' T i
  let C := fun n => ι ⁻¹' disjointed T n
  have hA (i : ℕ) : MeasurableSet (A i) :=
    ((ho i).preimage hi).measurableSet
  have hfirst (n : ℕ) : C n = disjointed A n := by
    ext p
    simp only [C, A, disjointed_eq_inter_compl, mem_inter_iff, mem_preimage,
      mem_iInter, mem_compl_iff]
  have hm (n : ℕ) : MeasurableSet (C n) := by
    rw [hfirst]
    exact MeasurableSet.disjointed hA n
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [hfirst, hfirst]
    exact disjoint_disjointed A hij
  have hc : (⋃ n, C n) = univ := by
    change (⋃ n, ι ⁻¹' disjointed T n) = univ
    rw [← preimage_iUnion, iUnion_disjointed, hu, preimage_univ]
  have hone (p : X) : ∃! n, p ∈ C n := by
    have hp : p ∈ ⋃ n, C n := by rw [hc]; exact mem_univ p
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    refine ⟨n, hn, ?_⟩
    intro j hj
    by_contra h
    exact Set.disjoint_left.mp (hd h) hj hn
  refine ⟨hfirst, hm, hd, hc, hone, ?_, ?_⟩
  · intro n
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, p, rfl⟩
    · rintro ⟨hy, p, rfl⟩
      exact ⟨p, hy, rfl⟩
  · intro n p
    simp only [mem_preimage, disjointed_eq_inter_compl, mem_inter_iff,
      mem_iInter, mem_compl_iff]

-- Removing the open part outside the compact image keeps the intersection
-- measurable. In particular this argument never extends a chart continuously.
private theorem closedTrace
    {Y : Type} [TopologicalSpace Y]
    (χ : OpenPartialHomeomorph (Model 2) Y)
    (D : Set (Model 2)) (hm : MeasurableSet D) (hs : D ⊆ χ.source)
    (R : Set Y) (hr : IsClosed R) :
    MeasurableSet (D ∩ χ ⁻¹' R) ∧
    MeasurableSet (D ∩ χ ⁻¹' Rᶜ) := by
  let O := χ.source ∩ χ ⁻¹' Rᶜ
  have ho : IsOpen O :=
    χ.continuousOn.isOpen_inter_preimage χ.open_source hr.isOpen_compl
  have he : D ∩ χ ⁻¹' Rᶜ = D ∩ O := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hs hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  have ht : MeasurableSet (D ∩ χ ⁻¹' Rᶜ) := by
    rw [he]
    exact hm.inter ho.measurableSet
  have hb : D ∩ χ ⁻¹' R = D \ (D ∩ χ ⁻¹' Rᶜ) := by
    ext x
    change (x ∈ D ∧ χ x ∈ R) ↔ x ∈ D ∧ ¬ (x ∈ D ∧ χ x ∉ R)
    tauto
  refine ⟨?_, ht⟩
  rw [hb]
  exact hm.diff ht

-- Compare both parametrizations on one member. The inverse direction uses
-- only the source of the partial homeomorphism, never an arbitrary extension.
private theorem traceInOneChart
    {X Y : Type} [TopologicalSpace Y]
    (ι : X → Y) (hi : Injective ι)
    (χ : OpenPartialHomeomorph (Model 2) Y)
    (D : Set (Model 2)) (hs : D ⊆ χ.source)
    (S : Set Y) (he : χ '' D = S) :
    let C := ι ⁻¹' S
    let q := χ.symm ∘ ι
    let B := D ∩ χ ⁻¹' range ι
    C ⊆ ι ⁻¹' χ.target ∧
    q '' C = B ∧
    χ '' B = ι '' C ∧
    InjOn q C ∧ InjOn χ B ∧
    (∀ p ∈ C, q p ∈ B ∧ χ (q p) = ι p) ∧
    (∀ x ∈ B, ∃! p, p ∈ C ∧ q p = x) ∧
    (∀ A : Set X, A ⊆ C → q '' A = D ∩ χ ⁻¹' (ι '' A)) := by
  let C := ι ⁻¹' S
  let q := χ.symm ∘ ι
  let B := D ∩ χ ⁻¹' range ι
  have hrep (p : X) (hp : p ∈ C) : ∃ x ∈ D, χ x = ι p := by
    change ι p ∈ χ '' D
    rw [he]
    exact hp
  have ht : C ⊆ ι ⁻¹' χ.target := by
    intro p hp
    obtain ⟨x, hx, heq⟩ := hrep p hp
    exact show ι p ∈ χ.target from heq ▸ χ.map_source (hs hx)
  have hforward (p : X) (hp : p ∈ C) : χ (q p) = ι p :=
    χ.right_inv (ht hp)
  have hmem (p : X) (hp : p ∈ C) : q p ∈ B := by
    obtain ⟨x, hx, heq⟩ := hrep p hp
    refine ⟨?_, p, (hforward p hp).symm⟩
    change χ.symm (ι p) ∈ D
    rw [← heq, χ.left_inv (hs hx)]
    exact hx
  have hsub (A : Set X) (ha : A ⊆ C) : q '' A = D ∩ χ ⁻¹' (ι '' A) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hmem p (ha hp)).1, p, hp, (hforward p (ha hp)).symm⟩
    · rintro ⟨hx, p, hp, heq⟩
      refine ⟨p, hp, ?_⟩
      change χ.symm (ι p) = x
      rw [heq, χ.left_inv (hs hx)]
  have hback (x : Model 2) (hx : x ∈ B) : ∃ p ∈ C, q p = x := by
    obtain ⟨p, hp⟩ := hx.2
    have hc : p ∈ C := by
      change ι p ∈ S
      rw [hp, ← he]
      exact ⟨x, hx.1, rfl⟩
    refine ⟨p, hc, ?_⟩
    change χ.symm (ι p) = x
    rw [hp, χ.left_inv (hs hx.1)]
  have him : q '' C = B :=
    Subset.antisymm (image_subset_iff.mpr (fun {_} hp => hmem _ hp)) (fun {x} hx => hback x hx)
  have hinj : InjOn q C := by
    intro p hp r hr hpr
    exact hi ((hforward p hp).symm.trans ((congrArg χ hpr).trans (hforward r hr)))
  have hχ : InjOn χ B := by
    intro x hx y hy hxy
    exact (χ.left_inv (hs hx.1)).symm.trans
      ((congrArg χ.symm hxy).trans (χ.left_inv (hs hy.1)))
  refine ⟨ht, him, ?_, hinj, hχ, fun p hp => ⟨hmem p hp, hforward p hp⟩, ?_, hsub⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hback x hx
      exact ⟨p, hp, (hforward p hp).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨q p, hmem p hp, hforward p hp⟩
  · intro x hx
    obtain ⟨p, hp, heq⟩ := hback x hx
    exact ⟨p, ⟨hp, heq⟩, fun r hr => hinj hr.1 hp (hr.2.trans heq.symm)⟩

/-- A common enumeration for the tube, the surface and the proper source.
The coordinate domains keep the complete trace of the source including its
boundary. Each smaller source set has the corresponding exact trace too. -/
theorem firstTubeDomainsRecoverExactlyTheProperSourcePatches :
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
    let T := fun n => surfaceChart d (e n) '' W (e n)
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let ι := Completion.surfaceCore d
    let χ := fun n => surfaceChart d (e n)
    let C := fun n => ι ⁻¹' disjointed T n
    let B := fun n => D n ∩ χ n ⁻¹' range ι
    let q := fun n => (χ n).symm ∘ ι
    (⋃ n, disjointed U n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    (∀ n, C n = disjointed (fun i => ι ⁻¹' T i) n) ∧
    (∀ n, MeasurableSet (C n)) ∧
    Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (⋃ n, C n) = univ ∧
    (∀ p, ∃! n, p ∈ C n) ∧
    (∀ n p, p ∈ C n ↔ ι p ∈ T n ∧ ∀ i < n, ι p ∉ T i) ∧
    IsCompact (range ι) ∧
    ∀ n,
      C n ⊆ goodCorePatch d (e n) ∧
      MeasurableSet (D n) ∧ MeasurableSet (B n) ∧
      D n ⊆ W (e n) ∧
      χ n '' D n = disjointed T n ∧
      L₀ (e n) '' D n = disjointed V n ∧
      q n '' C n = B n ∧
      χ n '' B n = ι '' C n ∧
      ι '' C n = disjointed T n ∩ range ι ∧
      MeasurableSet (D n ∩ χ n ⁻¹' (range ι)ᶜ) ∧
      InjOn (q n) (C n) ∧ InjOn (χ n) (B n) ∧
      (∀ p ∈ C n, q n p ∈ B n ∧ χ n (q n p) = ι p) ∧
      (∀ x ∈ B n, ∃! p, p ∈ C n ∧ q n p = x) ∧
      (∀ A : Set (PuncturedSource d), A ⊆ C n →
        q n '' A = D n ∩ χ n ⁻¹' (ι '' A)) ∧
      (∀ p ∈ C n, L₀ (e n) (q n p) = Completion.surfaceMap d (ι p)) ∧
      L₀ (e n) '' B n = Completion.surfaceMap d '' (ι '' C n) ∧
      (∀ p₀ : PuncturedSource d,
        (q n ∘ properSourceTotalization d p₀) ''
          ((Subtype.val : PuncturedSource d → Model 2) '' C n) = B n) ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed U n ↔ baseCoordinates z ∈ D n := by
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
  obtain ⟨e, ho, hu, _, _, _, hU, hV, _, _, _, _, _, _, _, _, _, hm, _, _, hbase⟩ :=
    countableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers
      G D' W s P O L₀ hs hopen hW hid hL hsrc hread
  let T := fun n => surfaceChart d (e n) '' W (e n)
  let U := fun n => (D' (e n)).chart.target
  let V := fun n => L₀ (e n) '' W (e n)
  let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
  let ι := Completion.surfaceCore d
  let χ := fun n => surfaceChart d (e n)
  let C := fun n => ι ⁻¹' disjointed T n
  let B := fun n => D n ∩ χ n ⁻¹' range ι
  let q := fun n => (χ n).symm ∘ ι
  have hcont : Continuous ι := G.surfaceCore_smooth.continuous
  have hinj : Injective ι :=
    (CompletionSeamTopology.completion_core_embeddings d).2.1.injective
  let _ : CompactSpace (PuncturedSource d) :=
    isCompact_iff_compactSpace.mp
      (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius)
  have hk : IsCompact (range ι) := isCompact_range hcont
  obtain ⟨hfirst, hmc, hd, hc, hone, him, hmin⟩ :=
    pullFirstCover ι hcont T ho hu
  refine ⟨e, hU, hV, hfirst, hmc, hd, hc, hone, hmin, hk, ?_⟩
  intro n
  obtain ⟨hw, _, ht, hv, _, _, hz⟩ := hbase n
  have hsD : D n ⊆ (χ n).source := hw.trans (hW (e n)).2
  obtain ⟨hb, hout⟩ := closedTrace (χ n) (D n) (hm n) hsD (range ι) hk.isClosed
  obtain ⟨hpatch, hq, hχ, hiq, hiχ, hforward, hback, hsub⟩ :=
    traceInOneChart ι hinj (χ n) (D n) hsD (disjointed T n) ht
  have hLq (p : PuncturedSource d) (hp : p ∈ C n) :
      L₀ (e n) (q n p) = Completion.surfaceMap d (ι p) := by
    rw [hL]
    exact congrArg (Completion.surfaceMap d) (hforward p hp).2
  have hLimage : L₀ (e n) '' B n = Completion.surfaceMap d '' (ι '' C n) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, ⟨hp, heq⟩, _⟩ := hback x hx
      exact ⟨ι p, ⟨p, hp, rfl⟩, (hLq p hp).symm.trans (congrArg (L₀ (e n)) heq)⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨q n p, (hforward p hp).1, hLq p hp⟩
  have htotal (p₀ : PuncturedSource d) :
      (q n ∘ properSourceTotalization d p₀) ''
        ((Subtype.val : PuncturedSource d → Model 2) '' C n) = B n := by
    let τ := properSourceTotalization d p₀
    let j := (Subtype.val : PuncturedSource d → Model 2)
    have hpoint (p : PuncturedSource d) : (q n ∘ τ) (j p) = q n p :=
      congrArg (q n) (properSourceTotalization_coe d p₀ p)
    have himage : (q n ∘ τ) '' (j '' C n) = q n '' C n := by
      ext x
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, (hpoint p).symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨j p, ⟨p, hp, rfl⟩, hpoint p⟩
    exact himage.trans hq
  exact ⟨hpatch, hm n, hb, hw, ht, hv, hq, hχ, him n, hout, hiq, hiχ,
    hforward, hback, hsub, hLq, hLimage, htotal, hz⟩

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
    let T := fun n => surfaceChart d (e n) '' W (e n)
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let D := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    let ι := Completion.surfaceCore d
    let χ := fun n => surfaceChart d (e n)
    let C := fun n => ι ⁻¹' disjointed T n
    let B := fun n => D n ∩ χ n ⁻¹' range ι
    let q := fun n => (χ n).symm ∘ ι
    (⋃ n, disjointed U n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    (∀ n, C n = disjointed (fun i => ι ⁻¹' T i) n) ∧
    (∀ n, MeasurableSet (C n)) ∧
    Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (⋃ n, C n) = univ ∧
    (∀ p, ∃! n, p ∈ C n) ∧
    (∀ n p, p ∈ C n ↔ ι p ∈ T n ∧ ∀ i < n, ι p ∉ T i) ∧
    IsCompact (range ι) ∧
    ∀ n,
      C n ⊆ goodCorePatch d (e n) ∧
      MeasurableSet (D n) ∧ MeasurableSet (B n) ∧
      D n ⊆ W (e n) ∧
      χ n '' D n = disjointed T n ∧
      L₀ (e n) '' D n = disjointed V n ∧
      q n '' C n = B n ∧
      χ n '' B n = ι '' C n ∧
      ι '' C n = disjointed T n ∩ range ι ∧
      MeasurableSet (D n ∩ χ n ⁻¹' (range ι)ᶜ) ∧
      InjOn (q n) (C n) ∧ InjOn (χ n) (B n) ∧
      (∀ p ∈ C n, q n p ∈ B n ∧ χ n (q n p) = ι p) ∧
      (∀ x ∈ B n, ∃! p, p ∈ C n ∧ q n p = x) ∧
      (∀ A : Set (PuncturedSource d), A ⊆ C n →
        q n '' A = D n ∩ χ n ⁻¹' (ι '' A)) ∧
      (∀ p ∈ C n, L₀ (e n) (q n p) = Completion.surfaceMap d (ι p)) ∧
      L₀ (e n) '' B n = Completion.surfaceMap d '' (ι '' C n) ∧
      (∀ p₀ : PuncturedSource d,
        (q n ∘ properSourceTotalization d p₀) ''
          ((Subtype.val : PuncturedSource d → Model 2) '' C n) = B n) ∧
      ∀ z ∈ (D' (e n)).chart.source,
        (D' (e n)).chart z ∈ disjointed U n ↔ baseCoordinates z ∈ D n := firstTubeDomainsRecoverExactlyTheProperSourcePatches

end KnotHolonomy.ProofExecution20261113.OriginalFirstTubeDomainsRecoverExactlyTheProperSourcePatches
