import KnotHolonomy.ProofExecution20261113.OriginalSeamCutoffLeavesAFiniteNormalChartCover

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
open OriginalSeamCutoffLeavesAFiniteNormalChartCover

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalChartWeightsCompleteTheSeamCutoff

-- Multiplication is done before discarding any indices. Thus the support
-- and smoothness statements are available at arbitrary chart centres.
private theorem weightedChart :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (V : Completion.Surface d → ℝ)
  (φ : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2)
    (Completion.Surface d) Set.univ),
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ V →
  (∀ p, V p ∈ Set.Icc (0 : ℝ) 1) →
  IsCompact (tsupport V) →
  φ.IsSubordinate (localBaseSet d) →
  let ρ : Completion.Surface d → Completion.Surface d → ℝ :=
    fun i p => V p * φ i p
  ∀ i,
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ i) ∧
    (∀ p, 0 ≤ ρ i p) ∧
    (∀ p, ρ i p ≤ V p) ∧
    tsupport (ρ i) ⊆ localBaseSet d i ∧
    tsupport (ρ i) ⊆ tsupport V ∧
    HasCompactSupport (ρ i) ∧
    (∀ p, p ∉ localBaseSet d i → ρ i =ᶠ[𝓝 p] 0) ∧
    (∀ p, p ∉ localBaseSet d i → ρ i p = 0) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro V φ hV hv hc hφ i
  let f : Completion.Surface d → ℝ := fun p => V p * φ i p
  have hleft : tsupport f ⊆ tsupport V :=
    tsupport_mul_subset_left (f := V) (g := ⇑(φ i))
  have hright : tsupport f ⊆ tsupport (φ i) :=
    tsupport_mul_subset_right (f := V) (g := ⇑(φ i))
  have hlocal : tsupport f ⊆ localBaseSet d i := hright.trans (hφ i)
  have hcompact : HasCompactSupport f :=
    hc.of_isClosed_subset (isClosed_tsupport f) hleft
  have hnonneg : ∀ p, 0 ≤ f p := by
    intro p
    exact mul_nonneg (hv p).1 (φ.nonneg i p)
  have hle : ∀ p, f p ≤ V p := by
    intro p
    have hi : φ i p ≤ 1 := φ.toPartitionOfUnity.le_one i p
    exact mul_le_of_le_one_right (hv p).1 hi
  have hnear : ∀ p, p ∉ localBaseSet d i → f =ᶠ[𝓝 p] 0 := by
    intro p hp
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hlocal h))
  have hz : ∀ p, p ∉ localBaseSet d i → f p = 0 := by
    intro p hp
    exact image_eq_zero_of_notMem_tsupport (fun h => hp (hlocal h))
  exact ⟨hV.mul (φ i).contMDiff, hnonneg, hle, hlocal, hleft, hcompact, hnear, hz⟩

-- On the transition region the retained partition sums to one. Off that
-- region the multiplier is zero, even if some discarded charts are active.
private theorem finiteWeights :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  ∀ (s : Finset (Completion.Surface d))
  (φ : SmoothPartitionOfUnity (Completion.Surface d) (𝓡 2)
    (Completion.Surface d) Set.univ),
    (∀ p, τ p ∈ Set.Icc (0 : ℝ) 1) →
    (∀ i, i ∉ s → ∀ p ∈ C, p ∉ tsupport (φ i)) →
    (∀ p ∈ C, ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < φ i p) →
    (∀ p ∈ C, (∑ i ∈ s, φ i p) = 1) →
  let ρ : Completion.Surface d → Completion.Surface d → ℝ :=
    fun i p => V p * φ i p
  (∀ i, i ∉ s → ρ i = 0) ∧
  (∀ p, (∑ i ∈ s, ρ i p) = V p) ∧
  (∀ p, τ p + (∑ i ∈ s, ρ i p) = 1) ∧
  (∀ p, τ p = 1 → ∀ i, ρ i p = 0) ∧
  ∀ p, τ p ≠ 1 → ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < ρ i p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  dsimp only
  intro s φ hbounds hout hpos hsum
  let ρ : Completion.Surface d → Completion.Surface d → ℝ :=
    fun i p => V p * φ i p
  have hdiscard : ∀ i, i ∉ s → ρ i = 0 := by
    intro i hi
    funext p
    change V p * φ i p = 0
    by_cases hp : p ∈ C
    · have hz : φ i p = 0 :=
        image_eq_zero_of_notMem_tsupport (hout i hi p hp)
      rw [hz, mul_zero]
    · have hz : V p = 0 := image_eq_zero_of_notMem_tsupport hp
      rw [hz, zero_mul]
  have htotal : ∀ p, (∑ i ∈ s, ρ i p) = V p := by
    intro p
    change (∑ i ∈ s, V p * φ i p) = V p
    rw [← Finset.mul_sum]
    by_cases hp : p ∈ C
    · rw [hsum p hp, mul_one]
    · have hz : V p = 0 := image_eq_zero_of_notMem_tsupport hp
      rw [hz, zero_mul]
  have hunit : ∀ p, τ p + (∑ i ∈ s, ρ i p) = 1 := by
    intro p
    rw [htotal p]
    change τ p + (1 - τ p) = 1
    rw [add_comm, sub_add_cancel]
  have hone : ∀ p, τ p = 1 → ∀ i, ρ i p = 0 := by
    intro p hp i
    change (1 - τ p) * φ i p = 0
    rw [hp, sub_self, zero_mul]
  refine ⟨hdiscard, htotal, hunit, hone, ?_⟩
  intro p hp
  have hv : 0 < V p := sub_pos.mpr (lt_of_le_of_ne (hbounds p).2 hp)
  have hmem : p ∈ C := subset_closure (mem_support.mpr hv.ne')
  obtain ⟨i, hi, hbase, hφ⟩ := hpos p hmem
  exact ⟨i, hi, hbase, mul_pos hv hφ⟩

-- Equality of closed supports is stronger than a statement about the
-- values on the support boundary. Finiteness makes the union closed.
private theorem jointSupport :
    ∀ {X : Type} [TopologicalSpace X] (V : X → ℝ)
      (s : Finset X) (ρ : X → X → ℝ),
    (∀ i, tsupport (ρ i) ⊆ tsupport V) →
    (∀ p, (∑ i ∈ s, ρ i p) = V p) →
    tsupport V = ⋃ i ∈ s, tsupport (ρ i) := by
  intro X _ V s ρ hs hsum
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (⋃ i ∈ s, tsupport (ρ i)) :=
      isClosed_biUnion_finset (fun i _ => isClosed_tsupport (ρ i))
    refine closure_minimal ?_ hclosed
    intro p hp
    by_contra hmiss
    have hz : ∀ i ∈ s, ρ i p = 0 := by
      intro i hi
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hmiss (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hmem⟩⟩)
    exact (mem_support.mp hp) ((hsum p).symm.trans (Finset.sum_eq_zero hz))
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨_, hmem⟩ := mem_iUnion.mp hi
    exact hs i hmem

-- The same open set works for every index, including centres outside s.
-- It lies inside the seam and is independent of any local fibre coordinates.
private theorem unchangedEnds :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  ∀ ρ : Completion.Surface d → Completion.Surface d → ℝ,
    tsupport τ ⊆ seamDomain d →
    Disjoint C (closedEnds d) →
    (∀ i, tsupport (ρ i) ⊆ C) →
    IsOpen Cᶜ ∧ closedEnds d ⊆ Cᶜ ∧ Cᶜ ⊆ seamDomain d ∧
    (∀ p ∈ Cᶜ, τ p = 1 ∧ ∀ i, ρ i p = 0) ∧
    (∀ p ∈ Cᶜ, ∀ i, ρ i =ᶠ[𝓝 p] 0) ∧
    ∀ᶠ p in 𝓝ˢ (closedEnds d), τ p = 1 ∧ ∀ i, ρ i p = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  dsimp only
  intro ρ hseam hd hs
  have hop : IsOpen Cᶜ := (isClosed_tsupport V).isOpen_compl
  have hends : closedEnds d ⊆ Cᶜ := by
    intro p hp hmem
    exact Set.disjoint_left.mp hd hmem hp
  have hone : ∀ p ∈ Cᶜ, τ p = 1 := by
    intro p hp
    have hz : 1 - τ p = 0 := image_eq_zero_of_notMem_tsupport (f := V) hp
    exact (sub_eq_zero.mp hz).symm
  have hsub : Cᶜ ⊆ seamDomain d := by
    intro p hp
    apply hseam
    apply subset_closure
    apply mem_support.mpr
    exact ne_of_eq_of_ne (hone p hp) one_ne_zero
  have hall : ∀ p ∈ Cᶜ, τ p = 1 ∧ ∀ i, ρ i p = 0 := by
    intro p hp
    refine ⟨hone p hp, ?_⟩
    intro i
    exact image_eq_zero_of_notMem_tsupport (fun h => hp (hs i h))
  refine ⟨hop, hends, hsub, hall, ?_, ?_⟩
  · intro p hp i
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hs i h))
  · have hmem : Cᶜ ∈ 𝓝ˢ (closedEnds d) :=
      mem_nhdsSet_iff_forall.mpr (fun p hp => hop.mem_nhds (hends hp))
    exact mem_of_superset hmem (fun p hp => hall p hp)

theorem the_normal_chart_weights_complete_the_seam_cutoff :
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
  ∃ (s : Finset (Completion.Surface d))
    (ρ : Completion.Surface d → Completion.Surface d → ℝ),
    (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
    (∀ i p, 0 ≤ ρ i p) ∧
    (∀ i p, ρ i p ≤ V p) ∧
    (∀ i, tsupport (ρ i) ⊆ localBaseSet d i) ∧
    (∀ i, tsupport (ρ i) ⊆ C) ∧
    (∀ i, HasCompactSupport (ρ i)) ∧
    (∀ i p, p ∉ localBaseSet d i → ρ i =ᶠ[𝓝 p] 0) ∧
    (∀ i p, p ∉ localBaseSet d i → ρ i p = 0) ∧
    (∀ i, i ∉ s → ρ i = 0) ∧
    (∀ p, (∑ i ∈ s, ρ i p) = V p) ∧
    (∀ p, τ p + (∑ i ∈ s, ρ i p) = 1) ∧
    (∀ p, τ p = 1 → ∀ i, ρ i p = 0) ∧
    (∀ p, τ p ≠ 1 → ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < ρ i p) ∧
    C = (⋃ i ∈ s, tsupport (ρ i)) ∧
    C ⊆ (⋃ i ∈ s, localBaseSet d i) ∧
    IsOpen Cᶜ ∧ closedEnds d ⊆ Cᶜ ∧ Cᶜ ⊆ seamDomain d ∧
    (∀ p ∈ Cᶜ, τ p = 1 ∧ ∀ i, ρ i p = 0) ∧
    (∀ p ∈ Cᶜ, ∀ i, ρ i =ᶠ[𝓝 p] 0) ∧
    ∀ᶠ p in 𝓝ˢ (closedEnds d), τ p = 1 ∧ ∀ i, ρ i p = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let V : Completion.Surface d → ℝ := fun p => 1 - τ p
  let C := tsupport V
  obtain ⟨hτ, hbounds, hseam, hone, hV, hv, hd, hcore, hc,
    φ, s, hφ, _, hout, hpos, hcover, hsum⟩ :=
    the_seam_cutoff_leaves_a_finite_normal_chart_cover d
  let ρ : Completion.Surface d → Completion.Surface d → ℝ :=
    fun i p => V p * φ i p
  have hchart := weightedChart d V φ hV hv hc hφ
  have hsub : ∀ i, tsupport (ρ i) ⊆ C := fun i => (hchart i).2.2.2.2.1
  obtain ⟨hdiscard, htotal, hunit, hfixed, hactive⟩ :=
    finiteWeights d s φ hbounds hout hpos hsum
  have hsupport : C = ⋃ i ∈ s, tsupport (ρ i) :=
    jointSupport V s ρ hsub htotal
  have hends := unchangedEnds d ρ hseam hd hsub
  exact ⟨hτ, hbounds, hseam, hone, hV, hv, hd, hcore, hc,
    s, ρ, fun i => (hchart i).1,
    fun i => (hchart i).2.1,
    fun i => (hchart i).2.2.1,
    fun i => (hchart i).2.2.2.1, hsub,
    fun i => (hchart i).2.2.2.2.2.1,
    fun i => (hchart i).2.2.2.2.2.2.1,
    fun i => (hchart i).2.2.2.2.2.2.2,
    hdiscard, htotal, hunit, hfixed, hactive, hsupport, hcover, hends⟩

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
  ∃ (s : Finset (Completion.Surface d))
    (ρ : Completion.Surface d → Completion.Surface d → ℝ),
    (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
    (∀ i p, 0 ≤ ρ i p) ∧
    (∀ i p, ρ i p ≤ V p) ∧
    (∀ i, tsupport (ρ i) ⊆ localBaseSet d i) ∧
    (∀ i, tsupport (ρ i) ⊆ C) ∧
    (∀ i, HasCompactSupport (ρ i)) ∧
    (∀ i p, p ∉ localBaseSet d i → ρ i =ᶠ[𝓝 p] 0) ∧
    (∀ i p, p ∉ localBaseSet d i → ρ i p = 0) ∧
    (∀ i, i ∉ s → ρ i = 0) ∧
    (∀ p, (∑ i ∈ s, ρ i p) = V p) ∧
    (∀ p, τ p + (∑ i ∈ s, ρ i p) = 1) ∧
    (∀ p, τ p = 1 → ∀ i, ρ i p = 0) ∧
    (∀ p, τ p ≠ 1 → ∃ i ∈ s, p ∈ localBaseSet d i ∧ 0 < ρ i p) ∧
    C = (⋃ i ∈ s, tsupport (ρ i)) ∧
    C ⊆ (⋃ i ∈ s, localBaseSet d i) ∧
    IsOpen Cᶜ ∧ closedEnds d ⊆ Cᶜ ∧ Cᶜ ⊆ seamDomain d ∧
    (∀ p ∈ Cᶜ, τ p = 1 ∧ ∀ i, ρ i p = 0) ∧
    (∀ p ∈ Cᶜ, ∀ i, ρ i =ᶠ[𝓝 p] 0) ∧
    ∀ᶠ p in 𝓝ˢ (closedEnds d), τ p = 1 ∧ ∀ i, ρ i p = 0 := the_normal_chart_weights_complete_the_seam_cutoff

end KnotHolonomy.ProofExecution20261113.OriginalNormalChartWeightsCompleteTheSeamCutoff
