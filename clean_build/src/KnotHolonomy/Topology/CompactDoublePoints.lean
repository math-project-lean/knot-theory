import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Separation.Hausdorff

/-! Actual off-diagonal coincidence pairs on compact domains.
Local injectivity rules out accumulation on the removed diagonal. Actual local
isolation then makes the compact coincidence set finite. Derivative hypotheses
implying the two local conditions are separate geometric obligations. -/

open Set Function Filter
open scoped Topology

namespace KnotHolonomy.Topology.CompactDoublePoints

variable {X Y : Type*}

/-- The actual ordered distinct source pairs with equal image. -/
def orderedDoublePairs (f : X → Y) : Set (X × X) :=
  {p | p.1 ≠ p.2 ∧ f p.1 = f p.2}

/-- The actual image set of those pairs, not a set of formal labels. -/
def doubleImageSet (f : X → Y) : Set Y :=
  (fun p : X × X => f p.1) '' orderedDoublePairs f

@[simp] theorem mem_orderedDoublePairs (f : X → Y) (p : X × X) :
    p ∈ orderedDoublePairs f ↔ p.1 ≠ p.2 ∧ f p.1 = f p.2 := Iff.rfl

@[simp] theorem mem_doubleImageSet (f : X → Y) (y : Y) :
    y ∈ doubleImageSet f ↔ ∃ a b : X, a ≠ b ∧ f a = y ∧ f b = y := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, heq⟩, hy⟩
    exact ⟨a, b, hab, hy, heq.symm.trans hy⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    exact ⟨(a, b), ⟨hab, ha.trans hb.symm⟩, ha⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Local injectivity excludes limits on the diagonal; Hausdorff continuity
excludes limits with unequal images. -/
theorem orderedDoublePairs_isClosed [T2Space Y] (f : X → Y) (hf : Continuous f)
    (hlocal : ∀ x : X, ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ InjOn f u) :
    IsClosed (orderedDoublePairs f) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases hdiag : p.1 = p.2
  · obtain ⟨u, hu, hpu, hinj⟩ := hlocal p.1
    have hpv : p.2 ∈ u := hdiag ▸ hpu
    filter_upwards [(hu.prod hu).mem_nhds (show p ∈ u ×ˢ u from ⟨hpu, hpv⟩)] with q hq
    intro hqpair
    exact hqpair.1 (hinj hq.1 hq.2 hqpair.2)
  · have hne : f p.1 ≠ f p.2 := fun he => hp ⟨hdiag, he⟩
    filter_upwards [(isOpen_ne_fun (hf.comp continuous_fst)
      (hf.comp continuous_snd)).mem_nhds hne] with q hq
    exact fun hqpair => hq hqpair.2

/-- Compactness of the actual off-diagonal coincidence locus. -/
theorem orderedDoublePairs_isCompact [CompactSpace X] [T2Space Y]
    (f : X → Y) (hf : Continuous f)
    (hlocal : ∀ x : X, ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ InjOn f u) :
    IsCompact (orderedDoublePairs f) :=
  (orderedDoublePairs_isClosed f hf hlocal).isCompact

omit [TopologicalSpace Y] in
/-- The local condition says that equal-image pairs near an actual pair must
be that same ordered pair. It is the conclusion to obtain from the actual IFT. -/
theorem orderedDoublePairs_isDiscrete (f : X → Y)
    (hisolated : ∀ p ∈ orderedDoublePairs f, ∃ u : Set (X × X),
      IsOpen u ∧ p ∈ u ∧ ∀ q ∈ u, q ∈ orderedDoublePairs f → q = p) :
    IsDiscrete (orderedDoublePairs f) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  obtain ⟨u, hu, hpu, huniq⟩ := hisolated p hp
  refine ⟨u, hu, ?_⟩
  ext q
  constructor
  · intro hq
    exact mem_singleton_iff.mpr (huniq q hq.1 hq.2)
  · intro hq
    rcases mem_singleton_iff.mp hq with rfl
    exact ⟨hpu, hp⟩

/-- Actual finiteness follows from compactness and locally isolated pairs. -/
theorem orderedDoublePairs_finite [CompactSpace X] [T2Space Y]
    (f : X → Y) (hf : Continuous f)
    (hlocal : ∀ x : X, ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ InjOn f u)
    (hisolated : ∀ p ∈ orderedDoublePairs f, ∃ u : Set (X × X),
      IsOpen u ∧ p ∈ u ∧ ∀ q ∈ u, q ∈ orderedDoublePairs f → q = p) :
    (orderedDoublePairs f).Finite :=
  (orderedDoublePairs_isCompact f hf hlocal).finite
    (orderedDoublePairs_isDiscrete f hisolated)

/-- In particular the actual set of double images is finite. -/
theorem doubleImageSet_finite [CompactSpace X] [T2Space Y]
    (f : X → Y) (hf : Continuous f)
    (hlocal : ∀ x : X, ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ InjOn f u)
    (hisolated : ∀ p ∈ orderedDoublePairs f, ∃ u : Set (X × X),
      IsOpen u ∧ p ∈ u ∧ ∀ q ∈ u, q ∈ orderedDoublePairs f → q = p) :
    (doubleImageSet f).Finite :=
  (orderedDoublePairs_finite f hf hlocal hisolated).image _

end KnotHolonomy.Topology.CompactDoublePoints
