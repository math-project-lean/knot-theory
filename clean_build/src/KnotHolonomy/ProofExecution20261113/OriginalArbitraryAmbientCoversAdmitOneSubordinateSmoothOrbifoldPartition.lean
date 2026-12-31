import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
open OriginalASDAmbientHasOneCountableOrbifoldPartition
open scoped Classical
set_option maxRecDepth 16500
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000

namespace KnotHolonomy.ProofExecution20261113.OriginalArbitraryAmbientCoversAdmitOneSubordinateSmoothOrbifoldPartition

universe u v

/-- In ordinary coordinates the center has parameter zero.  A radius
chosen using the composite into the ambient space controls every smaller
open ball, with the same label for all those balls. -/
private theorem ordinary_ball_in_cover
    {V : Type} [MetricSpace V] [Zero V]
    {M : Type u} [TopologicalSpace M]
    {I : Type v} (O : I → Set M)
    (hopen : ∀ i, IsOpen (O i))
    (hcover : ∀ q, ∃ i, q ∈ O i)
    (f : V → M)
    (hf : ContinuousAt f 0) :
    ∃ R : ℝ, 0 < R ∧
      ∃ i, ∀ r : ℝ, r < R →
        ∀ z ∈ Metric.ball (0 : V) r, f z ∈ O i := by
  obtain ⟨i, hi⟩ := hcover (f 0)
  have hmem : O i ∈ 𝓝 (f 0) :=
    (hopen i).mem_nhds hi
  have hpre : f ⁻¹' O i ∈ 𝓝 (0 : V) :=
    hf.preimage_mem_nhds hmem
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨R, hR, i, ?_⟩
  intro r hr z hz
  have hzR : z ∈ Metric.ball (0 : V) R :=
    Metric.ball_subset_ball hr.le hz
  exact hball hzR

/-- At an axis center the continuity statement is relative to the
uniformizing source.  The closed ball inclusion is supplied later by
the window, so no extension of the lift outside its source is needed. -/
private theorem axis_ball_in_cover
    {V : Type} [MetricSpace V]
    {M : Type u} [TopologicalSpace M]
    {I : Type v} (O : I → Set M)
    (hopen : ∀ i, IsOpen (O i))
    (hcover : ∀ q, ∃ i, q ∈ O i)
    (U : Set V) (Φ : V → M) (x : V)
    (hΦ : ContinuousOn Φ U) :
    ∃ R : ℝ, 0 < R ∧
      (x ∈ U → ∃ i, ∀ r : ℝ, r < R →
        Metric.closedBall x r ⊆ U → Φ '' Metric.ball x r ⊆ O i) := by
  by_cases hx : x ∈ U
  · obtain ⟨i, hi⟩ := hcover (Φ x)
    have hmem : O i ∈ 𝓝 (Φ x) := (hopen i).mem_nhds hi
    have hpre : Φ ⁻¹' O i ∈ 𝓝[U] x :=
      (hΦ x hx).preimage_mem_nhdsWithin hmem
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
    refine ⟨R, hR, fun _ => ⟨i, ?_⟩⟩
    intro r hr hshell q hq
    obtain ⟨z, hz, rfl⟩ := hq
    have hzU : z ∈ U :=
      hshell (Metric.ball_subset_closedBall hz)
    have hzR : z ∈ Metric.ball x R :=
      Metric.ball_subset_ball hr.le hz
    exact hball ⟨hzR, hzU⟩
  · exact ⟨1, zero_lt_one, fun h => (hx h).elim⟩

/-- Keep exactly the indices meeting X. Local finiteness of the
discarded family makes the complement of its union open. -/
private theorem isolate_compact_indices
    {M : Type u} [TopologicalSpace M]
    (F : ℕ → Set M)
    (hloc : LocallyFinite F)
    (hclosed : ∀ n, IsClosed (F n))
    (X : Set M) (hX : IsCompact X) :
    ∃ (J : Finset ℕ) (Y : Set M),
      IsOpen Y ∧ X ⊆ Y ∧
      (∀ n ∈ J, (F n ∩ X).Nonempty) ∧
      ∀ n ∉ J, Disjoint Y (F n) := by
  classical
  have hfin : {n | (F n ∩ X).Nonempty}.Finite :=
    hloc.finite_nonempty_inter_compact hX
  let J := hfin.toFinset
  have hJ (n : ℕ) : n ∈ J ↔ (F n ∩ X).Nonempty :=
    hfin.mem_toFinset
  let D := {n : ℕ // n ∉ J}
  let Z : Set M := ⋃ d : D, F d.val
  have hsub : LocallyFinite (fun d : D => F d.val) :=
    hloc.comp_injective (show Injective (fun d : D => d.val) from
      Subtype.val_injective)
  have hZ : IsClosed Z :=
    hsub.isClosed_iUnion (fun d => hclosed d.val)
  have hXZ : X ⊆ Zᶜ := by
    intro x hx hxZ
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hxZ
    have hmeet : (F d.val ∩ X).Nonempty := ⟨x, hd, hx⟩
    exact d.property ((hJ d.val).mpr hmeet)
  refine ⟨J, Zᶜ, hZ.isOpen_compl, hXZ, ?_, ?_⟩
  · intro n hn
    exact (hJ n).mp hn
  · intro n hn
    refine Set.disjoint_left.mpr ?_
    intro x hx hxn
    let d : D := ⟨n, hn⟩
    have hxZ : x ∈ Z := Set.mem_iUnion.mpr ⟨d, hxn⟩
    exact hx hxZ

/-- The same finite sum works at every point of the open neighborhood.
Using the subtype sum keeps its index identical to the label domain. -/
private theorem sum_on_retained_indices
    {M : Type u} [TopologicalSpace M]
    (η : ℕ → M → ℝ)
    (hsum : ∀ q, ∑ᶠ n, η n q = 1)
    (J : Finset ℕ) (Y : Set M)
    (haway : ∀ n ∉ J, Disjoint Y (tsupport (η n))) :
    ∀ q ∈ Y, ∑ n : ↥J, η n.val q = 1 := by
  classical
  intro q hq
  have hs : Function.support (fun n => η n q) ⊆ (J : Set ℕ) := by
    intro n hn
    change n ∈ J
    by_contra hmiss
    have hqT : q ∈ tsupport (η n) :=
      subset_tsupport (η n) hn
    exact Set.disjoint_left.mp (haway n hmiss) hq hqT
  calc
    (∑ n : ↥J, η n.val q) = ∑ n ∈ J, η n q :=
      Finset.sum_coe_sort J (fun n => η n q)
    _ = ∑ᶠ n, η n q :=
      (finsum_eq_sum_of_support_subset _ hs).symm
    _ = 1 := hsum q

/-- Choose cover labels only on indices whose supports meet the
compact set. This also handles the empty compact set and empty cover. -/
private theorem label_compact_partition
    {M : Type u} [TopologicalSpace M]
    {I : Type v} (O : I → Set M)
    (η : ℕ → M → ℝ)
    (hloc : LocallyFinite (fun n => tsupport (η n)))
    (hsum : ∀ q, ∑ᶠ n, η n q = 1)
    (hsub : ∀ n, (tsupport (η n)).Nonempty →
      ∃ i, tsupport (η n) ⊆ O i)
    (X : Set M) (hX : IsCompact X) :
    ∃ (J : Finset ℕ) (σ : ↥J → I) (Y : Set M),
      IsOpen Y ∧ X ⊆ Y ∧
      (∀ n : ↥J, tsupport (η n.val) ⊆ O (σ n)) ∧
      (∀ n ∉ J, Disjoint Y (tsupport (η n))) ∧
      ∀ q ∈ Y, ∑ n : ↥J, η n.val q = 1 := by
  classical
  have hclosed (n : ℕ) : IsClosed (tsupport (η n)) :=
    isClosed_closure
  obtain ⟨J, Y, hY, hXY, hmeet, haway⟩ :=
    isolate_compact_indices (fun n => tsupport (η n)) hloc hclosed X hX
  have hlabels (n : ↥J) : ∃ i, tsupport (η n.val) ⊆ O i := by
    obtain ⟨x, hx, _⟩ := hmeet n.val n.property
    exact hsub n.val ⟨x, hx⟩
  choose σ hσ using hlabels
  exact ⟨J, σ, Y, hY, hXY, hσ, haway,
    sum_on_retained_indices η hsum J Y haway⟩

theorem the_given_open_cover_has_a_single_lift_smooth_partition_with_a_fixed_finite_labeling_near_each_compact_set :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    0 < ν → S.GeometryConditions →
    ∀ {I : Type v} (O : I → Set M), (∀ i, IsOpen (O i)) → (∀ q, ∃ i, q ∈ O i) →
    let SmoothLift := fun (b : M → ℝ) =>
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Φ := ASDGeometry.uniformizingMap G ν C.chart
        ContDiffOn ℝ ∞ (b ∘ Φ) U ∧
          ∀ a : ℤ, Set.EqOn ((b ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (b ∘ Φ) U
    ∃ η : ℕ → M → ℝ,
      LocallyFinite (fun n => tsupport (η n)) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η n) ∧ HasCompactSupport (η n) ∧
        (∀ q, 0 ≤ η n q ∧ η n q ≤ 1) ∧ SmoothLift (η n)) ∧
      (∀ q, ∑ᶠ n, η n q = 1) ∧
      (∀ n, (tsupport (η n)).Nonempty → ∃ i, tsupport (η n) ⊆ O i) ∧
      ∀ X : Set M, IsCompact X →
        ∃ (J : Finset ℕ) (σ : ↥J → I) (Y : Set M),
          IsOpen Y ∧ X ⊆ Y ∧
          (∀ n : ↥J, tsupport (η n.val) ⊆ O (σ n)) ∧
          (∀ n ∉ J, Disjoint Y (tsupport (η n))) ∧
          ∀ q ∈ Y, ∑ n : ↥J, η n.val q = 1 := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro hν hGeom I O hopen hcover SmoothLift

  let V := Model 4
  let L : P → V ≃L[ℝ] V := fun _ => ContinuousLinearEquiv.refl ℝ V
  let c := fun a : P => extChartAt (𝓡 4) a
  let coord := fun (a : P) (z : V) => c a a + L a z
  let qMap := fun (a : P) (z : V) => (c a).symm (coord a z)
  let f := fun (a : P) (z : V) => (qMap a z).val

  -- Continuity at parameter zero uses the inverse chart at its own center.
  have hf (a : P) : ContinuousAt (f a) 0 := by
    have hcoord : ContinuousAt (coord a) 0 :=
      continuousAt_const.add (L a).continuous.continuousAt
    have hzero : coord a 0 = c a a := by
      change c a a + L a 0 = c a a
      rw [map_zero, add_zero]
    have hinv : ContinuousAt (c a).symm (coord a 0) := by
      rw [hzero]
      exact continuousAt_extChartAt_symm (I := 𝓡 4) a
    have hq : ContinuousAt (qMap a) 0 := hinv.comp hcoord
    exact continuous_subtype_val.continuousAt.comp hq

  have hOrd (a : P) :
      ∃ R : ℝ, 0 < R ∧
        ∃ i, ∀ r : ℝ, r < R →
          ∀ z ∈ Metric.ball (0 : V) r, f a z ∈ O i :=
    ordinary_ball_in_cover O hopen hcover (f a) (hf a)
  choose rOrd hrOrd using hOrd
  have hOrdPos (a : P) : 0 < rOrd a := (hrOrd a).1

  let A := Completion.Surface disk
  let C := fun s : A => S.atlas.charts s
  let U := fun s : A => ASDGeometry.uniformizingSource G ν (C s).chart
  let Φ := fun s : A => ASDGeometry.uniformizingMap G ν (C s).chart
  let x₀ := fun s : A =>
    (C s).chart.chart.symm (Completion.surfaceMap disk s)
  have hΦ (s : A) : ContinuousOn (Φ s) (U s) := by
    let F := ASDGeometry.normalUniformizingCoordinates ν
    have hF : Continuous F :=
      ASDGeometry.normalUniformizingCoordinates_continuous ν
    have hmaps : MapsTo F (U s) (C s).chart.chart.source :=
      fun _ hz => hz
    exact (C s).chart.chart.continuousOn.comp hF.continuousOn hmaps

  have hAxis (s : A) :
      ∃ R : ℝ, 0 < R ∧
        (x₀ s ∈ U s → ∃ i, ∀ r : ℝ, r < R →
          Metric.closedBall (x₀ s) r ⊆ U s →
          Φ s '' Metric.ball (x₀ s) r ⊆ O i) :=
    axis_ball_in_cover O hopen hcover (U s) (Φ s) (x₀ s) (hΦ s)
  choose rAxis hrAxis using hAxis
  have hAxisPos (s : A) : 0 < rAxis s := (hrAxis s).1

  obtain ⟨W, η, _, hW, _, hloc, hη, hsum, _⟩ :=
    the_same_original_ambient_has_one_countable_locally_finite_orbifold_partition
      S hν hGeom L rOrd rAxis hOrdPos hAxisPos

  -- The two radius bounds control the actual images used by the parent.
  have hwindow (n : ℕ) (hne : (W n).Nonempty) :
      ∃ i, W n ⊆ O i := by
    rcases (hW n).2.2 with hempty | hreg | hax
    · exact (hne.ne_empty hempty).elim
    · obtain ⟨a, r, _, _, hr, _, himage, _⟩ := hreg
      obtain ⟨i, hi⟩ := (hrOrd a).2
      refine ⟨i, ?_⟩
      rw [himage]
      intro q hq
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨z, hz, rfl⟩ := hp
      exact hi r hr z hz
    · obtain ⟨s, r, _, _, hr, hx, _, _, hshell, himage, _⟩ := hax
      obtain ⟨i, hi⟩ := (hrAxis s).2 hx
      refine ⟨i, ?_⟩
      rw [himage]
      exact hi r hr hshell

  have hsub (n : ℕ) (hne : (tsupport (η n)).Nonempty) :
      ∃ i, tsupport (η n) ⊆ O i := by
    have hinside : tsupport (η n) ⊆ W n := (hη n).2.2.1
    obtain ⟨i, hi⟩ := hwindow n (hne.mono hinside)
    exact ⟨i, hinside.trans hi⟩

  refine ⟨η, hloc, ?_, hsum, hsub, ?_⟩
  · intro n
    obtain ⟨hsmooth, hcompact, _, hbds, hlift⟩ := hη n
    exact ⟨hsmooth, hcompact, hbds, hlift⟩
  · exact label_compact_partition O η hloc hsum hsub

end KnotHolonomy.ProofExecution20261113.OriginalArbitraryAmbientCoversAdmitOneSubordinateSmoothOrbifoldPartition
