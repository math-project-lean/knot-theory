import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology NNReal

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactZeroSurgeryNeedsOnlyTheActualArrowsAtTheCenter

universe u v

set_option maxHeartbeats 1950000000

private theorem remove_unreadable_points
    {X : Type u} [TopologicalSpace X] [Zero X]
    {Q : Type v} [TopologicalSpace Q] [T2Space Q]
    {π₀ : X → Q} {K : Set X} {C : Set Q} {s : ℝ≥0 → X} {f : X → ℝ≥0}
    {a : ℝ≥0} (ha : 0 < a)
    (hp : Continuous π₀) (hk : IsCompact K) (hc : IsCompact C) (hout : π₀ 0 ∉ C)
    (hf : ContinuousAt f 0) (hf0 : f 0 = 0)
    (hcenter : ∀ x ∈ K, π₀ x = π₀ 0 → x = 0)
    (hread : ∀ᶠ x in 𝓝 (0 : X), x ∈ K → π₀ x = π₀ (s (f x))) :
    ∃ B : Set Q, IsCompact B ∧ π₀ 0 ∉ B ∧
      ∀ q ∈ C ∪ π₀ '' K, q ∉ B → q ∈ (π₀ ∘ s) '' Iio a := by
  have hsmall : ∀ᶠ x in 𝓝 (0 : X), f x < a :=
    hf.eventually_mem (Iio_mem_nhds (show f 0 < a by rw [hf0]; exact ha))
  obtain ⟨D, hD, hDo, hD0⟩ := mem_nhds_iff.mp (hsmall.and hread)
  refine ⟨C ∪ π₀ '' (K \ D), hc.union ((hk.diff hDo).image hp), ?_, ?_⟩
  · rintro (h | ⟨x, hx, he⟩)
    · exact hout h
    · exact hx.2 (by rw [hcenter x hx.1 he]; exact hD0)
  · intro q hq hgood
    rcases hq with h | ⟨x, hx, rfl⟩
    · exact (hgood (Or.inl h)).elim
    · have hxD : x ∈ D := by
        by_contra h
        exact hgood (Or.inr ⟨x, ⟨hx, h⟩, rfl⟩)
      have h : f x < a ∧ (x ∈ K → π₀ x = π₀ (s (f x))) := hD hxD
      exact ⟨f x, h.1, (h.2 hx).symm⟩

private theorem separate_initial_segment
    {Q : Type v} [TopologicalSpace Q] [T2Space Q]
    {g : ℝ≥0 → Q} {a : ℝ≥0} {B : Set Q}
    (ha : 0 < a) (hg : ContinuousOn g (Iic a))
    (hb : IsCompact B) (h0 : g 0 ∉ B) :
    ∃ d : ℝ≥0, 0 < d ∧ d ≤ a ∧ ∀ t ≤ d, g t ∉ B := by
  have hc : ContinuousAt g 0 :=
    hg.continuousAt (mem_of_superset (Iio_mem_nhds ha) Iio_subset_Iic_self)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ≥0), g t ∈ Bᶜ :=
    hc.eventually_mem (hb.isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨b, hb0, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.mp hev
  obtain ⟨d, hd, hdb⟩ := exists_between (lt_min ha hb0)
  exact ⟨d, hd, (lt_min_iff.mp hdb).1.le, fun _ ht =>
    hsub (ht.trans_lt (lt_min_iff.mp hdb).2)⟩

private theorem relative_segment_open
    {Q : Type v} [TopologicalSpace Q] [T2Space Q]
    {g : ℝ≥0 → Q} {a d : ℝ≥0} {B Z : Set Q}
    (hg : ContinuousOn g (Iic a)) (hi : InjOn g (Iic a))
    (hb : IsCompact B)
    (hcover : ∀ q ∈ Z, q ∉ B → q ∈ g '' Iio a)
    (hda : d ≤ a) (hsep : ∀ t ≤ d, g t ∉ B) :
    IsOpen {z : Z | z.val ∈ g '' Iio d} := by
  have htail : IsCompact (g '' Icc d a) :=
    isCompact_Icc.image_of_continuousOn (hg.mono fun _ ht => ht.2)
  have heq : {z : Z | z.val ∈ g '' Iio d} =
      (Subtype.val : Z → Q) ⁻¹' (B ∪ g '' Icc d a)ᶜ := by
    ext z
    change z.val ∈ g '' Iio d ↔ z.val ∉ B ∪ g '' Icc d a
    constructor
    · rintro ⟨t, ht, he⟩
      change t < d at ht
      rw [← he]
      rintro (h | ⟨u, hu, hue⟩)
      · exact hsep t ht.le h
      · have heq : u = t := hi hu.2 (ht.le.trans hda) hue
        exact ht.not_ge (hu.1.trans heq.le)
    · intro h
      have hnb : z.val ∉ B := fun hz => h (Or.inl hz)
      obtain ⟨t, ht, he⟩ := hcover z.val z.property hnb
      change t < a at ht
      refine ⟨t, ?_, he⟩
      exact lt_of_not_ge fun hdt => h (Or.inr ⟨t, ⟨hdt, ht.le⟩, he⟩)
  rw [heq]
  exact (hb.union htail).isClosed.isOpen_compl.preimage continuous_subtype_val

private theorem recover_open_parameter
    {Q : Type v} [TopologicalSpace Q] [T2Space Q]
    {g : ℝ≥0 → Q} {d : ℝ≥0} {Z : Set Q}
    (hg : ContinuousOn g (Iic d)) (hi : InjOn g (Iic d))
    (hm : MapsTo g (Iic d) Z) :
    ∃ e : Iio d ≃ₜ {z : Z | z.val ∈ g '' Iio d},
      ∀ t, (e t).val.val = g t.val := by
  let U := {z : Z | z.val ∈ g '' Iio d}
  let F : Iio d → U := fun t =>
    ⟨⟨g t.val, hm (Iio_subset_Iic_self t.property)⟩, t.val, t.property, rfl⟩
  have hb : Function.Bijective F := by
    constructor
    · intro t u he
      exact Subtype.ext (hi (Iio_subset_Iic_self t.property) (Iio_subset_Iic_self u.property)
        (congrArg (fun z : U => z.val.val) he))
    · intro z
      obtain ⟨t, ht, he⟩ := z.property
      exact ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext he)⟩
  let e := Equiv.ofBijective F hb
  have hF : Continuous F := by
    have h : Continuous fun t : Iio d => g t.val :=
      (hg.mono Iio_subset_Iic_self).domRestrict
    have hz : Continuous fun t : Iio d => (⟨g t.val, hm (Iio_subset_Iic_self t.property)⟩ : Z) :=
      h.subtype_mk (fun t => hm (Iio_subset_Iic_self t.property))
    exact hz.subtype_mk (fun t => show g t.val ∈ g '' Iio d from ⟨t.val, t.property, rfl⟩)
  let G : Icc (0 : ℝ≥0) d → Q := fun t => g t.val
  have hG : Continuous G := (hg.mono (show Icc 0 d ⊆ Iic d from fun _ h => h.2)).domRestrict
  have hGi : Function.Injective G :=
    fun t u h => Subtype.ext (hi t.property.2 u.property.2 h)
  let j : U → Icc (0 : ℝ≥0) d :=
    fun z => ⟨(e.symm z).val, bot_le, Iio_subset_Iic_self (e.symm z).property⟩
  have hj : Continuous j := by
    apply (hG.isClosedEmbedding hGi).isEmbedding.continuous_iff.mpr
    have heq : G ∘ j = fun z : U => z.val.val := by
      funext z
      exact congrArg (fun y : U => y.val.val) (e.apply_symm_apply z)
    rw [heq]
    exact continuous_subtype_val.comp continuous_subtype_val
  have hback : Continuous e.symm := by
    have hvj : Continuous fun z : U => (j z).val := hj.subtype_val
    have hv : Continuous fun z : U => (e.symm z).val := hvj
    exact hv.subtype_mk (fun z => (e.symm z).property)
  exact ⟨⟨e, hF, hback⟩, fun _ => rfl⟩

theorem compact_zero_surgery_needs_only_the_actual_arrows_at_the_center :
  ∀ (X : Type u) [TopologicalSpace X] [Zero X] (Q : Type v) [TopologicalSpace Q] [T2Space Q]
    (π₀ : X → Q) (K : Set X) (C : Set Q) (s : ℝ≥0 → X) (f : X → ℝ≥0),
    Continuous π₀ → IsCompact K → IsCompact C → π₀ 0 ∉ C → s 0 = 0 →
    ContinuousAt f 0 → f 0 = 0 →
    (∀ x ∈ K, π₀ x = π₀ 0 → x = 0) →
    (∃ a : ℝ≥0, 0 < a ∧ ContinuousOn s (Set.Iic a) ∧
      (∀ t ≤ a, s t ∈ K ∧ f (s t) = t) ∧ Set.InjOn (π₀ ∘ s) (Set.Iic a)) →
    (∀ᶠ x in 𝓝 (0 : X), x ∈ K → π₀ x = π₀ (s (f x))) →
    let Z := C ∪ π₀ '' K
    IsCompact Z ∧ π₀ 0 ∈ Z ∧
    ∃ d : ℝ≥0, 0 < d ∧ Set.MapsTo (π₀ ∘ s) (Set.Iic d) Z ∧
      Set.InjOn (π₀ ∘ s) (Set.Iic d) ∧
      IsOpen {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d} ∧
      ∃ e : Set.Iio d ≃ₜ {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d},
        ∀ t, (e t).val.val = π₀ (s t.val) := by
  intro X _ _ Q _ _ π₀ K C s f hp hk hc hout hs0 hf hf0 hcenter hseg hread Z
  obtain ⟨a, ha, hs, hks, hi⟩ := hseg
  obtain ⟨B, hb, h0, hcover⟩ :=
    remove_unreadable_points ha hp hk hc hout hf hf0 hcenter hread
  have hg : ContinuousOn (π₀ ∘ s) (Iic a) := hp.comp_continuousOn hs
  have hstart : (π₀ ∘ s) 0 ∉ B := by
    change π₀ (s 0) ∉ B
    rw [hs0]
    exact h0
  obtain ⟨d, hd, hda, hsep⟩ := separate_initial_segment ha hg hb hstart
  have hsub : Iic d ⊆ Iic a := Iic_subset_Iic.mpr hda
  have hm : MapsTo (π₀ ∘ s) (Iic d) Z := by
    intro t ht
    exact Or.inr ⟨s t, (hks t (hsub ht)).1, rfl⟩
  have hmem : π₀ 0 ∈ Z := by
    have h := hm (show (0 : ℝ≥0) ∈ Iic d from hd.le)
    change π₀ (s 0) ∈ Z at h
    rwa [hs0] at h
  exact ⟨hc.union (hk.image hp), hmem, d, hd, hm, hi.mono hsub,
    relative_segment_open hg hi hb hcover hda hsep,
    recover_open_parameter (hg.mono hsub) (hi.mono hsub) hm⟩

private theorem checkedExpected :
  ∀ (X : Type u) [TopologicalSpace X] [Zero X] (Q : Type v) [TopologicalSpace Q] [T2Space Q]
    (π₀ : X → Q) (K : Set X) (C : Set Q) (s : ℝ≥0 → X) (f : X → ℝ≥0),
    Continuous π₀ → IsCompact K → IsCompact C → π₀ 0 ∉ C → s 0 = 0 →
    ContinuousAt f 0 → f 0 = 0 →
    (∀ x ∈ K, π₀ x = π₀ 0 → x = 0) →
    (∃ a : ℝ≥0, 0 < a ∧ ContinuousOn s (Set.Iic a) ∧
      (∀ t ≤ a, s t ∈ K ∧ f (s t) = t) ∧ Set.InjOn (π₀ ∘ s) (Set.Iic a)) →
    (∀ᶠ x in 𝓝 (0 : X), x ∈ K → π₀ x = π₀ (s (f x))) →
    let Z := C ∪ π₀ '' K
    IsCompact Z ∧ π₀ 0 ∈ Z ∧
    ∃ d : ℝ≥0, 0 < d ∧ Set.MapsTo (π₀ ∘ s) (Set.Iic d) Z ∧
      Set.InjOn (π₀ ∘ s) (Set.Iic d) ∧
      IsOpen {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d} ∧
      ∃ e : Set.Iio d ≃ₜ {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d},
        ∀ t, (e t).val.val = π₀ (s t.val) := compact_zero_surgery_needs_only_the_actual_arrows_at_the_center.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalCompactZeroSurgeryNeedsOnlyTheActualArrowsAtTheCenter
