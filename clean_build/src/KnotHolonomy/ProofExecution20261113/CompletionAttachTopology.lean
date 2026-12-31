import KnotHolonomy.FullContracts20261013.Completion
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
open Set Function Filter Topology TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "B73:BEGIN:NOT_PASS"; e.flush

private def normal {M : Type u} (A : Set M) (x y : Completion.Pieces M A) : Prop :=
  x = y ∨ Completion.seam A x y ∨ Completion.seam A y x

private theorem normal_equivalence {M : Type u} (A : Set M) : Equivalence (normal A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; exact Or.inl rfl
  · intro x y h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro x y z hxy hyz
    rcases hxy with h | h | h
    · subst y; exact hyz
    · rcases hyz with h' | h' | h'
      · subst z; exact Or.inr (Or.inl h)
      · rcases h with ⟨a, rfl, rfl⟩
        rcases h' with ⟨b, h, _⟩
        cases h
      · rcases h with ⟨a, rfl, rfl⟩
        rcases h' with ⟨b, hz, hy⟩
        have hab : a = b := by
          have hp : (a, Completion.endTimeZero) = (b, Completion.endTimeZero) := Sum.inr.inj hy
          exact congrArg Prod.fst hp
        subst b
        subst z
        exact Or.inl rfl
    · rcases hyz with h' | h' | h'
      · subst z; exact Or.inr (Or.inr h)
      · rcases h with ⟨a, hy, hx⟩
        rcases h' with ⟨b, hy', hz⟩
        have hab : a = b := Subtype.ext (Sum.inl.inj (hy.symm.trans hy'))
        subst b
        subst x
        subst z
        exact Or.inl rfl
      · rcases h with ⟨a, hy, hx⟩
        rcases h' with ⟨b, _, hy'⟩
        have : Sum.inl a.val = Sum.inr (b, Completion.endTimeZero) := hy.symm.trans hy'
        cases this

run_cmd do let e ← IO.getStderr; e.putStrLn "B73:NORMAL_FORM:NOT_PASS"; e.flush

theorem seamSetoid_iff :
    ∀ (M : Type u) (A : Set M) (x y : Completion.Pieces M A), (Completion.seamSetoid A).r x y ↔ x = y ∨ Completion.seam A x y ∨ Completion.seam A y x := by
  intro M A x y
  change Relation.EqvGen (Completion.seam A) x y ↔ normal A x y
  constructor
  · intro h
    induction h with
    | rel x y h => exact Or.inr (Or.inl h)
    | refl x => exact Or.inl rfl
    | symm x y _ ih => exact (normal_equivalence A).symm ih
    | trans x y z _ _ ih₁ ih₂ => exact (normal_equivalence A).trans ih₁ ih₂
  · rintro (h | h | h)
    · subst y; exact .refl _
    · exact .rel _ _ h
    · exact .symm _ _ (.rel _ _ h)

run_cmd do let e ← IO.getStderr; e.putStrLn "B73:CLOSED_MAP:NOT_PASS"; e.flush

theorem attach_quotient_closed :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] (A : Set M), IsClosed A → IsClosedMap (Quotient.mk (Completion.seamSetoid A)) := by
  intro M _ _ A hA Z hZ
  let q : Completion.Pieces M A → Completion.Attach M A := Quotient.mk (Completion.seamSetoid A)
  let ZM : Set M := Sum.inl ⁻¹' Z
  let ZC : Set (A × Completion.EndTime) := Sum.inr ⁻¹' Z
  let S : Set A := {a | (a, Completion.endTimeZero) ∈ ZC}
  let T : Set A := {a | a.val ∈ ZM}
  have hZM : IsClosed ZM := hZ.preimage continuous_inl
  have hZC : IsClosed ZC := hZ.preimage continuous_inr
  have hS : IsClosed S := hZC.preimage (continuous_id.prodMk continuous_const)
  have hT : IsClosed T := hZM.preimage continuous_subtype_val
  have hleft : IsClosed ((Sum.inl : M → Completion.Pieces M A) '' (Subtype.val '' S)) :=
    isClosedMap_inl _ (hA.isClosedMap_subtype_val _ hS)
  have hright : IsClosed ((Sum.inr : A × Completion.EndTime → Completion.Pieces M A) ''
      (T ×ˢ {Completion.endTimeZero})) :=
    isClosedMap_inr _ (hT.prod isClosed_singleton)
  have hsat : q ⁻¹' (q '' Z) = Z ∪
      ((Sum.inl : M → Completion.Pieces M A) '' (Subtype.val '' S)) ∪
      ((Sum.inr : A × Completion.EndTime → Completion.Pieces M A) ''
        (T ×ˢ {Completion.endTimeZero})) := by
    ext x
    constructor
    · rintro ⟨y, hy, heq⟩
      have hrel : (Completion.seamSetoid A).r y x := Quotient.exact heq
      rcases (seamSetoid_iff M A y x).mp hrel with h | h | h
      · subst x; exact Or.inl (Or.inl hy)
      · rcases h with ⟨a, rfl, rfl⟩
        exact Or.inr ⟨(a, Completion.endTimeZero), ⟨hy, rfl⟩, rfl⟩
      · rcases h with ⟨a, rfl, rfl⟩
        exact Or.inl (Or.inr ⟨a.val, ⟨a, hy, rfl⟩, rfl⟩)
    · rintro ((hx | ⟨m, ⟨a, ha, rfl⟩, rfl⟩) | ⟨p, ⟨ha, hp⟩, rfl⟩)
      · exact ⟨x, hx, rfl⟩
      · refine ⟨Sum.inr (a, Completion.endTimeZero), ha, ?_⟩
        exact Quotient.sound (.symm _ _ (.rel _ _ ⟨a, rfl, rfl⟩))
      · have hp' : p.2 = Completion.endTimeZero := hp
        rcases p with ⟨a, t⟩
        dsimp at hp'
        subst t
        refine ⟨Sum.inl a.val, ha, ?_⟩
        exact Quotient.sound (.rel _ _ ⟨a, rfl, rfl⟩)
  have hsclosed : IsClosed (q ⁻¹' (q '' Z)) := by
    rw [hsat]
    exact (hZ.union hleft).union hright
  exact isQuotientMap_quotient_mk'.isClosed_preimage.mp hsclosed

private theorem quotient_fiber_finite (M : Type u) (A : Set M)
    (z : Completion.Attach M A) :
    (Quotient.mk (Completion.seamSetoid A) ⁻¹' {z}).Finite := by
  classical
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  cases x with
  | inl m =>
    by_cases hm : m ∈ A
    · let a : A := ⟨m, hm⟩
      apply ((Set.finite_singleton (Sum.inr (a, Completion.endTimeZero))).insert (Sum.inl m)).subset
      intro y hy
      have hq : Quotient.mk (Completion.seamSetoid A) (Sum.inl m) =
          Quotient.mk (Completion.seamSetoid A) y := hy.symm
      rcases (seamSetoid_iff M A _ _).mp (Quotient.exact hq) with h | h | h
      · simp [h.symm]
      · rcases h with ⟨b, hb, rfl⟩
        have hab : a = b := Subtype.ext (Sum.inl.inj hb)
        subst b
        simp
      · rcases h with ⟨b, _, h⟩
        cases h
    · apply (Set.finite_singleton (Sum.inl m)).subset
      intro y hy
      have hq : Quotient.mk (Completion.seamSetoid A) (Sum.inl m) =
          Quotient.mk (Completion.seamSetoid A) y := hy.symm
      rcases (seamSetoid_iff M A _ _).mp (Quotient.exact hq) with h | h | h
      · simpa using h.symm
      · rcases h with ⟨b, hb, _⟩
        exact (hm ((Sum.inl.inj hb) ▸ b.property)).elim
      · rcases h with ⟨b, _, h⟩
        cases h
  | inr p =>
    rcases p with ⟨a, t⟩
    apply ((Set.finite_singleton (Sum.inl a.val)).insert (Sum.inr (a, t))).subset
    intro y hy
    have hq : Quotient.mk (Completion.seamSetoid A) (Sum.inr (a, t)) =
        Quotient.mk (Completion.seamSetoid A) y := hy.symm
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact hq) with h | h | h
    · simp [h.symm]
    · rcases h with ⟨b, h, _⟩
      cases h
    · rcases h with ⟨b, rfl, hb⟩
      have hab : a = b := congrArg Prod.fst (Sum.inr.inj hb)
      subst b
      simp
private def upper {M : Type u} (A : Set M) (W : Set (Completion.Pieces M A)) :
    Set (Completion.Attach M A) :=
  (Quotient.mk (Completion.seamSetoid A) '' Wᶜ)ᶜ

private theorem upper_open {M : Type u} [TopologicalSpace M] [T2Space M]
    {A : Set M} (hA : IsClosed A) {W : Set (Completion.Pieces M A)} (hW : IsOpen W) :
    IsOpen (upper A W) :=
  (attach_quotient_closed M A hA _ hW.isClosed_compl).isOpen_compl

private theorem mem_upper_iff {M : Type u} (A : Set M) (W : Set (Completion.Pieces M A))
    (z : Completion.Attach M A) : z ∈ upper A W ↔
      (Quotient.mk (Completion.seamSetoid A) ⁻¹' {z}) ⊆ W := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    apply h
    exact ⟨x, hn, hx⟩
  · intro h hz
    obtain ⟨x, hx, heq⟩ := hz
    exact hx (h (by simpa using heq))

private theorem upper_subset_of_preimage_subset {M : Type u} (A : Set M)
    (W : Set (Completion.Pieces M A)) (O : Set (Completion.Attach M A))
    (h : W ⊆ Quotient.mk (Completion.seamSetoid A) ⁻¹' O) : upper A W ⊆ O := by
  intro z hz
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  apply h
  exact (mem_upper_iff A W _).mp hz (by simp)

run_cmd do let e ← IO.getStderr; e.putStrLn "B73:SEPARATION:NOT_PASS"; e.flush

private theorem attach_t2 (M : Type u) [TopologicalSpace M] [T2Space M]
    (A : Set M) (hA : IsClosed A) : T2Space (Completion.Attach M A) := by
  classical
  refine ⟨?_⟩
  intro y z hyz
  let q : Completion.Pieces M A → Completion.Attach M A := Quotient.mk (Completion.seamSetoid A)
  let Fy : Set (Completion.Pieces M A) := q ⁻¹' {y}
  let Fz : Set (Completion.Pieces M A) := q ⁻¹' {z}
  have hd : Disjoint Fy Fz := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hyz (hx.symm.trans hy)
  obtain ⟨U, V, hU, hV, hFy, hFz, hUV⟩ :=
    SeparatedNhds.of_finite (quotient_fiber_finite M A y) (quotient_fiber_finite M A z) hd
  refine ⟨upper A U, upper A V, upper_open hA hU, upper_open hA hV, ?_, ?_, ?_⟩
  · exact (mem_upper_iff A U y).mpr hFy
  · exact (mem_upper_iff A V z).mpr hFz
  · apply Set.disjoint_left.mpr
    intro w hwU hwV
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    have hx : x ∈ (Quotient.mk (Completion.seamSetoid A) ⁻¹'
        {Quotient.mk (Completion.seamSetoid A) x}) := by simp
    have hxU : x ∈ U := (mem_upper_iff A U _).mp hwU hx
    have hxV : x ∈ V := (mem_upper_iff A V _).mp hwV hx
    exact Set.disjoint_left.mp hUV hxU hxV
run_cmd do let e ← IO.getStderr; e.putStrLn "B73:BASIS:NOT_PASS"; e.flush

private theorem attach_secondCountable (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (A : Set M) (hA : IsClosed A) :
    SecondCountableTopology (Completion.Attach M A) := by
  classical
  let q : Completion.Pieces M A → Completion.Attach M A := Quotient.mk (Completion.seamSetoid A)
  obtain ⟨b, hbcount, _, hb⟩ := exists_countable_basis (Completion.Pieces M A)
  let family : Set (Set (Completion.Attach M A)) :=
    (fun s : Set (Set (Completion.Pieces M A)) => upper A (⋃₀ s)) ''
      {s | s.Finite ∧ s ⊆ b}
  have hcount : family.Countable := (countable_ofPred_finite_subset hbcount).image _
  have hbase : IsTopologicalBasis family := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
      apply upper_open hA
      exact isOpen_sUnion (fun v hv => hb.isOpen (hs hv))
    · intro z O hz hO
      let P : Set (Set (Completion.Pieces M A)) :=
        {v | v ∈ b ∧ v ⊆ q ⁻¹' O}
      have hopen : IsOpen (q ⁻¹' O) := hO.preimage continuous_quotient_mk'
      have hcover : q ⁻¹' {z} ⊆ ⋃ v ∈ P, v := by
        intro x hx
        have hxO : x ∈ q ⁻¹' O := by
          change q x = z at hx
          change q x ∈ O
          rw [hx]
          exact hz
        obtain ⟨v, hvb, hxv, hvsub⟩ := hb.exists_subset_of_mem_open hxO hopen
        exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨⟨hvb, hvsub⟩, hxv⟩⟩
      obtain ⟨s, hsP, hsfin, hscover⟩ :=
        (quotient_fiber_finite M A z).isCompact.elim_finite_subcover_image
          (fun v hv => hb.isOpen hv.1) hcover
      have hsb : s ⊆ b := fun v hv => (hsP hv).1
      have hsw : (⋃₀ s) ⊆ q ⁻¹' O := by
        intro x hx
        obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp hx
        exact (hsP hv).2 hxv
      have hFs : q ⁻¹' {z} ⊆ ⋃₀ s := by
        intro x hx
        obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp (hscover hx)
        exact mem_sUnion.mpr ⟨v, hv, hxv⟩
      refine ⟨upper A (⋃₀ s), ⟨s, ⟨hsfin, hsb⟩, rfl⟩, ?_, ?_⟩
      · exact (mem_upper_iff A _ z).mpr hFs
      · exact upper_subset_of_preimage_subset A _ O hsw
  exact hbase.secondCountableTopology hcount

run_cmd do let e ← IO.getStderr; e.putStrLn "B73:WHOLE:NOT_PASS"; e.flush

theorem attach_topological_properties :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] (A : Set M), IsClosed A → T2Space (Completion.Attach M A) ∧ SecondCountableTopology (Completion.Attach M A) := by
  intro M _ _ _ A hA
  exact ⟨attach_t2 M A hA, attach_secondCountable M A hA⟩
run_cmd do let e ← IO.getStderr; e.putStrLn "B73:ACTUAL_SPACES:NOT_PASS"; e.flush

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem completed_original_spaces :
    ∀ {K : Representative} (d : ImmersedDisk K), T2Space (Completion.Ambient d) ∧ SecondCountableTopology (Completion.Ambient d) ∧ T2Space (Completion.Surface d) ∧ SecondCountableTopology (Completion.Surface d) := by
  intro K d
  have hAmbient : IsClosed (Completion.AmbientBoundary d) := by
    exact (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  have hSurface : IsClosed (Completion.SourceBoundary d) := by
    exact (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  have h₁ := attach_topological_properties (GlobalBlowup d) (Completion.AmbientBoundary d) hAmbient
  have h₂ := attach_topological_properties (PuncturedSource d) (Completion.SourceBoundary d) hSurface
  exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B73:SOURCE_EOF:NOT_PASS"; e.flush
-- Entire source is an unregistered and unverified draft.
-- This source is not registered or verified.
end KnotHolonomy.ProofExecution20261113.CompletionAttachTopology






