import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# Persistence of separation on compact collections of pairs

SOURCE GRADE: Mathlib-only candidate proof source. This worker has not run Lean.
Compilation and theorem acceptance must be recorded separately by the root worker.

The first lemma assumes separation only on the specified compact pair set.
The later lemmas preserve separation of a closed outer set from every distinct
source point. They allow arbitrary collisions between two points outside that
outer set. Local injectivity on fixed neighborhoods is an explicit intermediate
hypothesis, intended to be supplied by a separate geometric construction.
These lemmas neither assume global injectivity at zero nor claim to solve the
original AllProperDomain goal.
-/

noncomputable section

open Set Function Filter Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v

namespace Independent0702.CompactCoincidencePersistence

variable {X : Type u} [TopologicalSpace X] {E : Type v} [MetricSpace E]

/-- Pointwise separation on a compact collection of source pairs persists
uniformly for parameters near zero. No global injectivity assumption is used. -/
theorem compact_pairs_eventually_ne {F : ℝ × X → E} (hF : Continuous F)
    {C : Set (X × X)} (hC : IsCompact C)
    (h0 : ∀ p ∈ C, F (0, p.1) ≠ F (0, p.2)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ C, F (ε, p.1) ≠ F (ε, p.2) := by
  apply hC.eventually_forall_of_forall_eventually
  intro p hp
  exact (isOpen_ne_fun
    (hF.comp (continuous_fst.prodMk continuous_snd.fst))
    (hF.comp (continuous_fst.prodMk continuous_snd.snd))).mem_nhds (h0 p hp)

variable [CompactSpace X]

/-- A finite open patch cover and actual local injectivity for small parameters
preserve outer separation. The compact far-pair set is restricted to pairs whose
first coordinate lies in the closed outer set `A`.

The hypothesis at zero does not restrict collisions between two points outside
`A`. A Hausdorff assumption on the source is not needed for this argument. -/
theorem eventually_outer_separated_of_finite_open_cover {F : ℝ × X → E}
    (hF : Continuous F) {A : Set X} (hA : IsClosed A)
    (h0 : ∀ x ∈ A, ∀ y : X, F (0, x) = F (0, y) → x = y)
    {ι : Type*} (I : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ I, IsOpen (U i))
    (hcover : (univ : Set X) ⊆ ⋃ i ∈ I, U i)
    (hlocal : ∀ i ∈ I, ∀ᶠ ε in 𝓝 (0 : ℝ),
      InjOn (fun x => F (ε, x)) (U i)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ x ∈ A, ∀ y : X, F (ε, x) = F (ε, y) → x = y := by
  classical
  let N : Set (X × X) := ⋃ i ∈ I, (U i) ×ˢ (U i)
  have hNo : IsOpen N := isOpen_iUnion fun i => isOpen_iUnion fun hi =>
    (hopen i hi).prod (hopen i hi)
  have hCc : IsCompact ((A ×ˢ (univ : Set X)) ∩ Nᶜ) :=
    ((hA.prod isClosed_univ).inter hNo.isClosed_compl).isCompact
  have hfar0 : ∀ p ∈ ((A ×ˢ (univ : Set X)) ∩ Nᶜ),
      F (0, p.1) ≠ F (0, p.2) := by
    intro p hp heq
    have hxy : p.1 = p.2 := h0 p.1 hp.1.1 p.2 heq
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hcover (mem_univ p.1))
    apply hp.2
    exact mem_iUnion₂.mpr ⟨i, hi, hpi, hxy ▸ hpi⟩
  have hfar_ne := compact_pairs_eventually_ne hF hCc hfar0
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ i ∈ I, InjOn (fun x => F (ε, x)) (U i) :=
    (Filter.eventually_all_finset I).mpr hlocal
  filter_upwards [hnear, hfar_ne] with ε hεnear hεfar
  intro x hx y heq
  by_cases hxy : (x, y) ∈ N
  · obtain ⟨i, hi, hxi, hyi⟩ := mem_iUnion₂.mp hxy
    exact hεnear i hi hxi hyi heq
  · exact False.elim (hεfar (x, y) ⟨⟨hx, mem_univ y⟩, hxy⟩ heq)

/-- Ordinary fixed-neighborhood local injectivity is sufficient to preserve
outer separation. Compactness supplies a finite interior cover and a common
parameter neighborhood; global injectivity at zero is never required. -/
theorem eventually_outer_separated_of_local_injOn {F : ℝ × X → E}
    (hF : Continuous F) {A : Set X} (hA : IsClosed A)
    (h0 : ∀ x ∈ A, ∀ y : X, F (0, x) = F (0, y) → x = y)
    (hlocal : ∀ x : X, ∃ U : Set X, U ∈ 𝓝 x ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), InjOn (fun y => F (ε, y)) U) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ x ∈ A, ∀ y : X, F (ε, x) = F (ε, y) → x = y := by
  classical
  choose U hUn hUinj using hlocal
  have hcover : (univ : Set X) ⊆ ⋃ x : X, interior (U x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hUn x)⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => interior (U x)) (fun _ => isOpen_interior) hcover
  apply eventually_outer_separated_of_finite_open_cover hF hA h0 I
    (fun x => interior (U x)) (fun _ _ => isOpen_interior) hI
  intro x _
  filter_upwards [hUinj x] with ε hε
  exact hε.mono interior_subset

end Independent0702.CompactCoincidencePersistence
