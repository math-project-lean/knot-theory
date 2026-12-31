import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Compact far-pair separation and global injectivity persistence

The hypotheses are joint continuity, actual injectivity at parameter zero,
and actual local injectivity on fixed neighborhoods for small parameters.
Compactness constructs the finite cover and all uniform parameter bounds.
No global injectivity stability certificate is an input.
-/
noncomputable section
open Set Function Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u v

namespace KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceCompactPairs

variable {X : Type u} [TopologicalSpace X] {E : Type v} [MetricSpace E]

/-- The actual distance between the images of two source points. -/
def pairGap (F : ℝ × X → E) (z : ℝ × (X × X)) : ℝ :=
  dist (F (z.1, z.2.1)) (F (z.1, z.2.2))

/-- Joint continuity gives joint continuity of the actual pair distance. -/
theorem pairGap_continuous {F : ℝ × X → E} (hF : Continuous F) :
    Continuous (pairGap F) := by
  exact (hF.comp (continuous_fst.prodMk continuous_snd.fst)).dist
    (hF.comp (continuous_fst.prodMk continuous_snd.snd))

/-- Injectivity at zero gives a strictly positive uniform distance on any
actual compact collection of distinct source pairs. Empty collections are allowed. -/
theorem compact_pair_gap_pos {F : ℝ × X → E} (hF : Continuous F)
    (h0 : Injective (fun x => F (0, x))) {C : Set (X × X)} (hC : IsCompact C)
    (hne : ∀ p ∈ C, p.1 ≠ p.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ C, δ ≤ pairGap F (0, p) := by
  have hcontinuous : Continuous (fun p : X × X => pairGap F (0, p)) :=
    (pairGap_continuous hF).comp (continuous_const.prodMk continuous_id)
  exact hC.exists_forall_le' hcontinuous.continuousOn (fun p hp =>
    dist_pos.mpr (fun heq => hne p hp (h0 heq)))

/-- A genuine positive gap on a compact collection persists uniformly in the
parameter by joint continuity and compactness. -/
theorem compact_pair_gap_preservation {F : ℝ × X → E} (hF : Continuous F)
    (h0 : Injective (fun x => F (0, x))) {C : Set (X × X)} (hC : IsCompact C)
    (hne : ∀ p ∈ C, p.1 ≠ p.2) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ p ∈ C, δ ≤ pairGap F (0, p)) ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ C, δ / 2 < pairGap F (ε, p) := by
  obtain ⟨δ, hδ, hgap⟩ := compact_pair_gap_pos hF h0 hC hne
  refine ⟨δ, hδ, hgap, hC.eventually_forall_of_forall_eventually ?_⟩
  intro p hp
  exact (pairGap_continuous hF).continuousAt.eventually
    (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (half_lt_self hδ) (hgap p hp)))

/-- The concrete compact far-pair gap excludes collisions for all sufficiently
small parameters. -/
theorem compact_pairs_eventually_ne {F : ℝ × X → E} (hF : Continuous F)
    (h0 : Injective (fun x => F (0, x))) {C : Set (X × X)} (hC : IsCompact C)
    (hne : ∀ p ∈ C, p.1 ≠ p.2) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ C, F (ε, p.1) ≠ F (ε, p.2) := by
  obtain ⟨δ, hδ, _, hgap⟩ := compact_pair_gap_preservation hF h0 hC hne
  filter_upwards [hgap] with ε hε
  intro p hp heq
  have hpos : 0 < pairGap F (ε, p) := lt_trans (half_pos hδ) (hε p hp)
  exact (lt_irrefl (0 : ℝ)) (by simpa only [pairGap, heq, dist_self] using hpos)

variable [CompactSpace X]

/-- An actual predicate valid on a fixed source neighborhood for all sufficiently
small parameters is valid uniformly on a compact source. Only finitely many
ordinary interior patches and their parameter neighborhoods are used. -/
theorem eventually_forall_of_local {R : ℝ → X → Prop}
    (hlocal : ∀ x : X, ∃ U : Set X, U ∈ 𝓝 x ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ U, R ε y) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : X, R ε x := by
  classical
  choose U hUn hUR using hlocal
  have hcover : (univ : Set X) ⊆ ⋃ x : X, interior (U x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hUn x)⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => interior (U x)) (fun _ => isOpen_interior) hcover
  have hfinite : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ I, ∀ y ∈ U x, R ε y :=
    (Filter.eventually_all_finset I).mpr (fun x _ => hUR x)
  filter_upwards [hfinite] with ε hε
  intro x
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI (mem_univ x))
  exact hε i hi x (interior_subset hxi)

/-- A finite ordinary open patch cover together with actual local injectivity
for small parameters gives actual global injectivity for small parameters.
The complement of the patch squares is constructed as a compact far-pair set. -/
theorem eventually_injective_of_finite_open_cover {F : ℝ × X → E}
    (hF : Continuous F) (h0 : Injective (fun x => F (0, x)))
    {ι : Type*} (I : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ I, IsOpen (U i))
    (hcover : (univ : Set X) ⊆ ⋃ i ∈ I, U i)
    (hlocal : ∀ i ∈ I, ∀ᶠ ε in 𝓝 (0 : ℝ), InjOn (fun x => F (ε, x)) (U i)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Injective (fun x => F (ε, x)) := by
  let N : Set (X × X) := ⋃ i ∈ I, (U i) ×ˢ (U i)
  have hNo : IsOpen N := isOpen_iUnion fun i => isOpen_iUnion fun hi =>
    (hopen i hi).prod (hopen i hi)
  have hCc : IsCompact Nᶜ := hNo.isClosed_compl.isCompact
  have hfar : ∀ p ∈ Nᶜ, p.1 ≠ p.2 := by
    intro p hp heq
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hcover (mem_univ p.1))
    apply hp
    exact mem_iUnion₂.mpr ⟨i, hi, hpi, heq ▸ hpi⟩
  have hfar_ne := compact_pairs_eventually_ne hF h0 hCc hfar
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i ∈ I, InjOn (fun x => F (ε, x)) (U i) :=
    (Filter.eventually_all_finset I).mpr hlocal
  filter_upwards [hnear, hfar_ne] with ε hεnear hεfar
  intro x y heq
  by_cases hxy : (x, y) ∈ N
  · obtain ⟨i, hi, hxi, hyi⟩ := mem_iUnion₂.mp hxy
    exact hεnear i hi hxi hyi heq
  · exact False.elim (hεfar (x, y) hxy heq)

/-- Ordinary neighborhood local-injectivity witnesses are sufficient.
Compactness selects finitely many interior patches and intersects only their
actual parameter neighborhoods; the global conclusion is then proved. -/
theorem eventually_injective_of_local_injOn {F : ℝ × X → E}
    (hF : Continuous F) (h0 : Injective (fun x => F (0, x)))
    (hlocal : ∀ x : X, ∃ U : Set X, U ∈ 𝓝 x ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), InjOn (fun y => F (ε, y)) U) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Injective (fun x => F (ε, x)) := by
  classical
  choose U hUn hUinj using hlocal
  have hcover : (univ : Set X) ⊆ ⋃ x : X, interior (U x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hUn x)⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => interior (U x)) (fun _ => isOpen_interior) hcover
  apply eventually_injective_of_finite_open_cover hF h0 I (fun x => interior (U x))
    (fun _ _ => isOpen_interior) hI
  intro x _
  filter_upwards [hUinj x] with ε hε
  exact hε.mono interior_subset

end KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceCompactPairs


