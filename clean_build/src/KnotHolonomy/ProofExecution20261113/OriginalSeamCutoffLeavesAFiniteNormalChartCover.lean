import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientLocalFactory CompletionNormalMetricSeam

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamCutoffLeavesAFiniteNormalChartCover

-- The two summands of the adjunction quotient exhaust the surface. The
-- cylinder includes time zero, so no choice at the glued boundary is needed.
private theorem compactCore :
    ∀ {K : Representative} (d : ImmersedDisk K),
      IsCompact (Set.range (Completion.surfaceCore d)) ∧
      (closedEnds d)ᶜ ⊆ Set.range (Completion.surfaceCore d) := by
  intro K d
  let : CompactSpace (PuncturedSource d) :=
    isCompact_iff_compactSpace.mp
      (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius)
  have hcore : Continuous (Completion.surfaceCore d) :=
    Completion.core_continuous (Completion.SourceBoundary d)
  refine ⟨isCompact_range hcore, ?_⟩
  intro p hp
  obtain ⟨x, hx⟩ := Quotient.exists_rep p
  cases x with
  | inl q => exact ⟨q, hx⟩
  | inr y => exact False.elim (hp ⟨y, hx⟩)

-- These are topological supports. Pointwise values on the two closed sets
-- would not suffice to exclude the boundary of the nonzero locus.
private theorem cutoffGeometry :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ ∧
  (∀ p, τ p ∈ Set.Icc (0 : ℝ) 1) ∧
  tsupport τ ⊆ seamDomain d ∧
  (∀ᶠ p in 𝓝ˢ (closedEnds d), τ p = 1) ∧
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ V ∧
  (∀ p, V p ∈ Set.Icc (0 : ℝ) 1) ∧
  Disjoint C (closedEnds d) ∧
  C ⊆ Set.range (Completion.surfaceCore d) ∧
  IsCompact C := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  obtain ⟨hzero, hone, hbounds⟩ := normalCutoff_spec d
  have hτ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ :=
    (normalCutoff d).contMDiff
  have hV : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ V :=
    (contMDiff_const (c := (1 : ℝ))).sub hτ
  have hrange : ∀ p, V p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    exact ⟨sub_nonneg.mpr (hbounds p).2, sub_le_self _ (hbounds p).1⟩
  have hz : {p | τ p = 0} ∈ 𝓝ˢ (seamDomain d)ᶜ := hzero
  have hseam : tsupport τ ⊆ seamDomain d := by
    intro p hp
    by_contra hn
    have hnear : τ =ᶠ[𝓝 p] 0 :=
      mem_nhdsSet_iff_forall.mp hz p hn
    exact notMem_tsupport_iff_eventuallyEq.mpr hnear hp
  have ho : {p | τ p = 1} ∈ 𝓝ˢ (closedEnds d) := hone
  have hdisj : Disjoint C (closedEnds d) := by
    apply Set.disjoint_left.mpr
    intro p hp hend
    have hloc : ∀ᶠ x in 𝓝 p, τ x = 1 :=
      mem_nhdsSet_iff_forall.mp ho p hend
    have hnear : V =ᶠ[𝓝 p] 0 := by
      filter_upwards [hloc] with x hx
      change 1 - τ x = 0
      exact sub_eq_zero.mpr hx.symm
    exact notMem_tsupport_iff_eventuallyEq.mpr hnear hp
  obtain ⟨hcompact, hcover⟩ := compactCore d
  have hsub : C ⊆ Set.range (Completion.surfaceCore d) := by
    intro p hp
    exact hcover (fun he => Set.disjoint_left.mp hdisj hp he)
  have hc : IsCompact C :=
    hcompact.of_isClosed_subset (isClosed_tsupport V) hsub
  exact ⟨hτ, hbounds, hseam, hone, hV, hrange, hdisj, hsub, hc⟩

-- The indexing type is the surface itself. In particular each coordinate
-- used later has the same centre as the corresponding local base set.
private theorem chartPartition :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∃ φ : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2)
      (Completion.Surface d) Set.univ,
    φ.IsSubordinate (localBaseSet d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  let : LocallyCompactSpace (Completion.Surface d) :=
    ChartedSpace.locallyCompactSpace (Model 2) _
  let : SigmaCompactSpace (Completion.Surface d) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  dsimp only
  apply SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (localBaseSet d) (localBaseSet_isOpen d)
  intro p _
  exact mem_iUnion.mpr ⟨p, localBaseSet_self d p⟩

-- Keep all indices whose closed support meets C. This also rules out
-- accumulation of discarded nonzero values at any point of C.
private theorem retainActiveCharts :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (C : Set (Completion.Surface d)), IsCompact C →
  ∀ φ : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2)
      (Completion.Surface d) Set.univ,
    φ.IsSubordinate (localBaseSet d) →
    ∃ s : Finset (Completion.Surface d),
    (∀ i, i ∈ s ↔ (tsupport (φ i) ∩ C).Nonempty) ∧
    (∀ i, i ∉ s → ∀ p ∈ C, p ∉ tsupport (φ i)) ∧
    (∀ p ∈ C, ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < φ i p) ∧
    C ⊆ (⋃ i ∈ s, localBaseSet d i) ∧
    ∀ p ∈ C, (∑ i ∈ s, φ i p) = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro C hc φ hφ
  classical
  have hlf : LocallyFinite (fun i => tsupport (φ i)) :=
    φ.locallyFinite.closure
  have hf : {i | (tsupport (φ i) ∩ C).Nonempty}.Finite :=
    hlf.finite_nonempty_inter_compact hc
  let s := hf.toFinset
  have hs : ∀ i, i ∈ s ↔ (tsupport (φ i) ∩ C).Nonempty := by
    intro i
    exact hf.mem_toFinset
  have hout : ∀ i, i ∉ s → ∀ p ∈ C, p ∉ tsupport (φ i) := by
    intro i hi p hp hmem
    exact hi ((hs i).mpr ⟨p, hmem, hp⟩)
  have hpos : ∀ p ∈ C, ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < φ i p := by
    intro p hp
    obtain ⟨i, hi⟩ := φ.exists_pos_of_mem (mem_univ p)
    have hmem : p ∈ tsupport (φ i) :=
      subset_closure (mem_support.mpr (ne_of_gt hi))
    exact ⟨i, (hs i).mpr ⟨p, hmem, hp⟩, hφ i hmem, hi⟩
  have hcover : C ⊆ ⋃ i ∈ s, localBaseSet d i := by
    intro p hp
    obtain ⟨i, hi, hbase, _⟩ := hpos p hp
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hbase⟩⟩
  refine ⟨s, hs, hout, hpos, hcover, ?_⟩
  intro p hp
  have hsub : support (fun i => φ i p) ⊆ (s : Set (Completion.Surface d)) := by
    intro i hi
    apply (hs i).mpr
    have hmem : p ∈ support (φ i) := hi
    exact ⟨p, subset_closure hmem, hp⟩
  calc
    (∑ i ∈ s, φ i p) = ∑ᶠ i, φ i p :=
      (finsum_eq_sum_of_support_subset _ hsub).symm
    _ = 1 := φ.sum_eq_one (mem_univ p)

theorem the_seam_cutoff_leaves_a_finite_normal_chart_cover :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ ∧
  (∀ p, τ p ∈ Set.Icc (0 : ℝ) 1) ∧
  tsupport τ ⊆ seamDomain d ∧
  (∀ᶠ p in 𝓝ˢ (closedEnds d), τ p = 1) ∧
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ V ∧
  (∀ p, V p ∈ Set.Icc (0 : ℝ) 1) ∧
  Disjoint C (closedEnds d) ∧
  C ⊆ Set.range (Completion.surfaceCore d) ∧
  IsCompact C ∧
  ∃ (φ : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2)
      (Completion.Surface d) Set.univ) (s : Finset (Completion.Surface d)),
    φ.IsSubordinate (localBaseSet d) ∧
    (∀ i, i ∈ s ↔ (tsupport (φ i) ∩ C).Nonempty) ∧
    (∀ i, i ∉ s → ∀ p ∈ C, p ∉ tsupport (φ i)) ∧
    (∀ p ∈ C, ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < φ i p) ∧
    C ⊆ (⋃ i ∈ s, localBaseSet d i) ∧
    ∀ p ∈ C, (∑ i ∈ s, φ i p) = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  obtain ⟨hτ, hbounds, hseam, hone, hV, hrange, hd, hcore, hc⟩ :=
    cutoffGeometry d
  obtain ⟨φ, hφ⟩ := chartPartition d
  obtain ⟨s, hs, hout, hpos, hcover, hsum⟩ :=
    retainActiveCharts d C hc φ hφ
  exact ⟨hτ, hbounds, hseam, hone, hV, hrange, hd, hcore, hc,
    φ, s, hφ, hs, hout, hpos, hcover, hsum⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ ∧
  (∀ p, τ p ∈ Set.Icc (0 : ℝ) 1) ∧
  tsupport τ ⊆ seamDomain d ∧
  (∀ᶠ p in 𝓝ˢ (closedEnds d), τ p = 1) ∧
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ V ∧
  (∀ p, V p ∈ Set.Icc (0 : ℝ) 1) ∧
  Disjoint C (closedEnds d) ∧
  C ⊆ Set.range (Completion.surfaceCore d) ∧
  IsCompact C ∧
  ∃ (φ : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2)
      (Completion.Surface d) Set.univ) (s : Finset (Completion.Surface d)),
    φ.IsSubordinate (localBaseSet d) ∧
    (∀ i, i ∈ s ↔ (tsupport (φ i) ∩ C).Nonempty) ∧
    (∀ i, i ∉ s → ∀ p ∈ C, p ∉ tsupport (φ i)) ∧
    (∀ p ∈ C, ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < φ i p) ∧
    C ⊆ (⋃ i ∈ s, localBaseSet d i) ∧
    ∀ p ∈ C, (∑ i ∈ s, φ i p) = 1 := the_seam_cutoff_leaves_a_finite_normal_chart_cover

end KnotHolonomy.ProofExecution20261113.OriginalSeamCutoffLeavesAFiniteNormalChartCover
