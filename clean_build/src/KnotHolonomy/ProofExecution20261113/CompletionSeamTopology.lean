import KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Maps.Basic

noncomputable section
open Set Function Filter Topology TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "B74:BEGIN:NOT_PASS"; e.flush

private theorem core_closed {M : Type u} [TopologicalSpace M] [T2Space M]
    (A : Set M) (hA : IsClosed A) : IsClosedEmbedding (Completion.core A) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact Completion.core_continuous A
  · intro x y h
    have hr := (seamSetoid_iff M A _ _).mp (Quotient.exact h)
    rcases hr with h | h | h
    · exact Sum.inl.inj h
    · rcases h with ⟨a, _, h⟩
      cases h
    · rcases h with ⟨a, _, h⟩
      cases h
  · intro s hs
    have hi : Completion.core A '' s = (Quotient.mk (Completion.seamSetoid A)) '' (Sum.inl '' s) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Sum.inl x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [hi]
    exact attach_quotient_closed M A hA _ (isClosedMap_inl _ hs)

private theorem core_interior_open {M : Type u} [TopologicalSpace M] [T2Space M]
    (A : Set M) (hA : IsClosed A) :
    IsOpenEmbedding (fun p : {q : M // q ∉ A} => Completion.core A p.val) := by
  let f : {q : M // q ∉ A} → Completion.Attach M A :=
    fun p => Completion.core A p.val
  have he : IsEmbedding f := (core_closed A hA).isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have hpre : Quotient.mk (Completion.seamSetoid A) ⁻¹' range f =
      (Sum.inl : M → Completion.Pieces M A) '' Aᶜ := by
    ext x
    constructor
    · rintro ⟨⟨m, hm⟩, heq⟩
      have hr := (seamSetoid_iff M A _ _).mp (Quotient.exact heq)
      rcases hr with h | h | h
      · exact ⟨m, hm, h⟩
      · rcases h with ⟨a, ha, hx⟩
        have hma : m = a.val := Sum.inl.inj ha
        exact (hm (hma ▸ a.property)).elim
      · rcases h with ⟨a, _, hx⟩
        cases hx
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, hm⟩, rfl⟩
  change IsOpen (Quotient.mk (Completion.seamSetoid A) ⁻¹' range f)
  rw [hpre]
  exact isOpenMap_inl _ hA.isOpen_compl

run_cmd do let e ← IO.getStderr; e.putStrLn "B74:CORE:NOT_PASS"; e.flush
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem completion_core_embeddings :
    ∀ {K : Representative} (d : ImmersedDisk K), IsClosedEmbedding (Completion.ambientCore d) ∧ IsClosedEmbedding (Completion.surfaceCore d) ∧ IsOpenEmbedding (fun p : {q : GlobalBlowup d // q ∉ Completion.AmbientBoundary d} => Completion.ambientCore d p.val) ∧ IsOpenEmbedding (fun p : {q : PuncturedSource d // q ∉ Completion.SourceBoundary d} => Completion.surfaceCore d p.val) := by
  intro K d
  have ha : IsClosed (Completion.AmbientBoundary d) :=
    (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  have hs : IsClosed (Completion.SourceBoundary d) :=
    (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  exact ⟨core_closed _ ha, core_closed _ hs, core_interior_open _ ha, core_interior_open _ hs⟩

-- Quotient representatives give a cover once the literal side charts have been
-- shown to contain their boundary-zero and every nonnegative-time end point.
private theorem chart_cover_from_representatives
    {M : Type u} (A : Set M) {S T X Y : Type u}
    (b₁ : S → A) (b₂ : T → A)
    (c₁ : X → Completion.Attach M A) (c₂ : Y → Completion.Attach M A)
    (hboundary : ∀ a : A, a ∈ range b₁ ∨ a ∈ range b₂)
    (hzero₁ : ∀ s, Completion.core A (b₁ s).val ∈ range c₁)
    (hzero₂ : ∀ t, Completion.core A (b₂ t).val ∈ range c₂)
    (hend₁ : ∀ s τ, Completion.endMap A (b₁ s, τ) ∈ range c₁)
    (hend₂ : ∀ t τ, Completion.endMap A (b₂ t, τ) ∈ range c₂) :
    ∀ q : Completion.Attach M A,
      (∃ p : M, p ∉ A ∧ Completion.core A p = q) ∨ q ∈ range c₁ ∨ q ∈ range c₂ := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  cases x with
  | inl m =>
    by_cases hm : m ∈ A
    · rcases hboundary ⟨m, hm⟩ with ⟨s, hs⟩ | ⟨t, ht⟩
      · right; left
        have hv := congrArg Subtype.val hs
        change (b₁ s).val = m at hv
        change Completion.core A m ∈ range c₁
        rw [← hv]
        exact hzero₁ s
      · right; right
        have hv := congrArg Subtype.val ht
        change (b₂ t).val = m at hv
        change Completion.core A m ∈ range c₂
        rw [← hv]
        exact hzero₂ t
    · exact Or.inl ⟨m, hm, rfl⟩
  | inr p =>
    rcases p with ⟨a, τ⟩
    rcases hboundary a with ⟨s, hs⟩ | ⟨t, ht⟩
    · right; left
      change Completion.endMap A (a, τ) ∈ range c₁
      rw [← hs]
      exact hend₁ s τ
    · right; right
      change Completion.endMap A (a, τ) ∈ range c₂
      rw [← ht]
      exact hend₂ t τ
private theorem ambient_boundary_cover {K : Representative} (d : ImmersedDisk K) :
    ∀ a : Completion.AmbientBoundary d,
      a ∈ range (Completion.outerBoundary d) ∨ a ∈ range (Completion.innerBoundary d) := by
  intro a
  have ha := a.property
  change a.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d) at ha
  rw [global_boundary_collar_ends d] at ha
  rcases ha with ⟨s, hs⟩ | ⟨s, hs⟩
  · left; refine ⟨s, ?_⟩
    exact Subtype.ext hs
  · right; refine ⟨s, ?_⟩
    exact Subtype.ext hs

private theorem source_boundary_cover {K : Representative} (d : ImmersedDisk K) :
    ∀ a : Completion.SourceBoundary d,
      a ∈ range (Completion.outerSourceBoundary d) ∨ a ∈ range (Completion.innerSourceBoundary d) := by
  intro a
  have ha := a.property
  change a.val ∈ (𝓡∂ 2).boundary (PuncturedSource d) at ha
  rw [← source_boundary_parametrizations] at ha
  rcases ha with ⟨s, hs⟩ | ⟨s, hs⟩
  · left; refine ⟨s, ?_⟩
    exact Subtype.ext hs
  · right; refine ⟨s, ?_⟩
    exact Subtype.ext hs
private theorem core_eq_core_iff {M : Type u} (A : Set M) (x y : M) :
    Completion.core A x = Completion.core A y ↔ x = y := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · exact Sum.inl.inj h
    · rcases h with ⟨a, _, h⟩; cases h
    · rcases h with ⟨a, _, h⟩; cases h
  · rintro rfl; rfl

private theorem end_eq_end_iff {M : Type u} (A : Set M)
    (x y : A × Completion.EndTime) :
    Completion.endMap A x = Completion.endMap A y ↔ x = y := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · exact Sum.inr.inj h
    · rcases h with ⟨a, h, _⟩; cases h
    · rcases h with ⟨a, h, _⟩; cases h
  · rintro rfl; rfl

private theorem core_eq_end_iff {M : Type u} (A : Set M) (x : M)
    (p : A × Completion.EndTime) :
    Completion.core A x = Completion.endMap A p ↔
      x = p.1.val ∧ p.2 = Completion.endTimeZero := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · cases h
    · rcases h with ⟨a, ha, hp⟩
      have hx : x = a.val := Sum.inl.inj ha
      have hp' : p = (a, Completion.endTimeZero) := Sum.inr.inj hp
      subst p
      exact ⟨hx, rfl⟩
    · rcases h with ⟨a, ha, _⟩; cases ha
  · rintro ⟨hx, ht⟩
    rcases p with ⟨a, t⟩
    dsimp at hx ht
    subst x; subst t
    exact Completion.core_eq_end_zero A a

-- The boundary side is exactly the intersection of the intrinsic boundary
-- with the actual collar image, including all original collar times.
run_cmd do let e ← IO.getStderr; e.putStrLn "B74:COLLARS:NOT_PASS"; e.flush

private theorem boundary_side_open_embedding
    {S T M : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace M]
    (A : Set M) (z : T) (C : S × T → M) (b : S → A)
    (hC : IsOpenEmbedding C)
    (hzero : ∀ s, (b s).val = C (s, z))
    (hboundary : ∀ p, C p ∈ A ↔ p.2 = z) : IsOpenEmbedding b := by
  have he : IsEmbedding b := by
    apply (IsEmbedding.of_comp_iff (f := b) IsEmbedding.subtypeVal).mp
    convert hC.isEmbedding.comp (isEmbedding_prodMkLeft z) using 1
    funext s
    exact hzero s
  refine ⟨he, ?_⟩
  have hr : range b = (Subtype.val : A → M) ⁻¹' range C := by
    ext a
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s, z), (hzero s).symm⟩
    · rintro ⟨⟨s, t⟩, ht⟩
      have hz : t = z := (hboundary (s, t)).mp (ht.symm ▸ a.property)
      subst t
      refine ⟨s, Subtype.ext ?_⟩
      exact (hzero s).trans ht
  rw [hr]
  exact hC.isOpen_range.preimage continuous_subtype_val

private theorem outer_boundary_open {K : Representative} (d : ImmersedDisk K) :
    IsOpenEmbedding (Completion.outerBoundary d) := by
  apply boundary_side_open_embedding (Completion.AmbientBoundary d)
    (globalCollarTimeZero d) (globalOuterCollar d) (Completion.outerBoundary d)
    (globalOuterCollar_isOpenEmbedding d)
  · intro s; rfl
  · intro p
    change (𝓡∂ 4).IsBoundaryPoint (globalOuterCollar d p) ↔ _
    rw [globalOuterCollar_boundary_iff_zero]
    constructor
    · intro h; exact Subtype.ext h
    · intro h; exact congrArg Subtype.val h

private theorem inner_boundary_open {K : Representative} (d : ImmersedDisk K) :
    IsOpenEmbedding (Completion.innerBoundary d) := by
  apply boundary_side_open_embedding (Completion.AmbientBoundary d)
    (globalCollarTimeZero d) (globalInnerCollar d) (Completion.innerBoundary d)
    (globalInnerCollar_isOpenEmbedding d)
  · intro s; rfl
  · intro p
    change (𝓡∂ 4).IsBoundaryPoint (globalInnerCollar d p) ↔ _
    rw [globalInnerCollar_boundary_iff_zero]
    constructor
    · intro h; exact Subtype.ext h
    · intro h; exact congrArg Subtype.val h

private theorem outer_source_boundary_open {K : Representative} (d : ImmersedDisk K) :
    IsOpenEmbedding (Completion.outerSourceBoundary d) := by
  apply boundary_side_open_embedding (Completion.SourceBoundary d)
    (globalCollarTimeZero d) (restrictedOuterSourceCollar d)
    (Completion.outerSourceBoundary d) (restrictedOuterSourceCollar_isOpenEmbedding d)
  · intro s
    exact (restrictedOuterSourceCollar_zero d s).symm
  · intro p
    have hpre := globalProperTransform_boundary_preimage d
    have hcollar := globalProperTransform_outer_collar d p
    have hb : restrictedOuterSourceCollar d p ∈ Completion.SourceBoundary d ↔
        globalOuterCollar d (K p.1, p.2) ∈ Completion.AmbientBoundary d := by
      change restrictedOuterSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
      rw [← hpre]
      change globalProperTransform d (restrictedOuterSourceCollar d p) ∈ Completion.AmbientBoundary d ↔
        globalOuterCollar d (K p.1, p.2) ∈ Completion.AmbientBoundary d
      rw [hcollar]
    rw [hb]
    change (𝓡∂ 4).IsBoundaryPoint (globalOuterCollar d (K p.1, p.2)) ↔ _
    rw [globalOuterCollar_boundary_iff_zero]
    constructor
    · intro h; exact Subtype.ext h
    · intro h; exact congrArg Subtype.val h

private theorem inner_source_boundary_open {K : Representative} (d : ImmersedDisk K) :
    IsOpenEmbedding (Completion.innerSourceBoundary d) := by
  apply boundary_side_open_embedding (Completion.SourceBoundary d)
    (globalCollarTimeZero d) (restrictedInnerSourceCollar d)
    (Completion.innerSourceBoundary d) (restrictedInnerSourceCollar_isOpenEmbedding d)
  · intro s
    exact (restrictedInnerSourceCollar_zero d s).symm
  · intro p
    have hpre := globalProperTransform_boundary_preimage d
    have hcollar := globalProperTransform_inner_collar d p
    have hb : restrictedInnerSourceCollar d p ∈ Completion.SourceBoundary d ↔
        globalInnerCollar d (unknotRepresentative p.1, p.2) ∈ Completion.AmbientBoundary d := by
      change restrictedInnerSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
      rw [← hpre]
      change globalProperTransform d (restrictedInnerSourceCollar d p) ∈ Completion.AmbientBoundary d ↔
        globalInnerCollar d (unknotRepresentative p.1, p.2) ∈ Completion.AmbientBoundary d
      rw [hcollar]
    rw [hb]
    change (𝓡∂ 4).IsBoundaryPoint (globalInnerCollar d (unknotRepresentative p.1, p.2)) ↔ _
    rw [globalInnerCollar_boundary_iff_zero]
    constructor
    · intro h; exact Subtype.ext h
    · intro h; exact congrArg Subtype.val h

run_cmd do let e ← IO.getStderr; e.putStrLn "B74:SEAMS:NOT_PASS"; e.flush

private def signedSeam {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} (A : Set M)
    (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (p : S × Completion.SeamTime d) : Completion.Attach M A :=
  if h : (p.2 : ℝ) ≤ 0 then
    Completion.core A (C (p.1, Completion.compactSeamTime d p.2 h))
  else Completion.endMap A (b p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)

private theorem signedSeam_injective {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
    (A : Set M) (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (hC : IsOpenEmbedding C) (hb : IsOpenEmbedding b) :
    Injective (signedSeam d A C b) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  by_cases ht : (t : ℝ) ≤ 0 <;> by_cases ht' : (t' : ℝ) ≤ 0
  · simp only [signedSeam, ht, ht', dite_eq_left] at h
    have hc := (core_eq_core_iff A _ _).mp h
    have hp := hC.injective hc
    have hs : s = s' := congrArg Prod.fst hp
    have htime : -(t : ℝ) = -(t' : ℝ) := congrArg (fun p => (p.2 : ℝ)) hp
    apply Prod.ext hs
    apply Subtype.ext
    linarith
  · simp only [signedSeam, ht, ht', dite_eq_left] at h
    have hz := ((core_eq_end_iff A _ _).mp h).2
    have hz' : (t' : ℝ) = 0 := congrArg Subtype.val hz
    have hp : 0 < (t' : ℝ) := lt_of_not_ge ht'
    linarith
  · simp only [signedSeam, ht, ht', dite_eq_left] at h
    have hz := ((core_eq_end_iff A _ _).mp h.symm).2
    have hz' : (t : ℝ) = 0 := congrArg Subtype.val hz
    have hp : 0 < (t : ℝ) := lt_of_not_ge ht
    linarith
  · simp only [signedSeam, ht, ht'] at h
    have he := (end_eq_end_iff A _ _).mp h
    have hs : s = s' := hb.injective (congrArg Prod.fst he)
    have htime : (t : ℝ) = (t' : ℝ) := congrArg (fun p => (p.2 : ℝ)) he
    exact Prod.ext hs (Subtype.ext htime)

private theorem signedSeam_continuous {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
    (A : Set M) (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (hC : Continuous C) (hb : Continuous b)
    (hzero : ∀ s, C (s, globalCollarTimeZero d) = (b s).val) :
    Continuous (signedSeam d A C b) := by
  let L : Set (S × Completion.SeamTime d) := {p | (p.2 : ℝ) ≤ 0}
  let R : Set (S × Completion.SeamTime d) := {p | 0 ≤ (p.2 : ℝ)}
  have htime : Continuous (fun p : S × Completion.SeamTime d => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hL : IsClosed L := isClosed_Iic.preimage htime
  have hR : IsClosed R := isClosed_Ici.preimage htime
  have hLc : ContinuousOn (signedSeam d A C b) L := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let F : L → S × CollarTime (globalCollarWidth d) := fun p =>
      (p.val.1, Completion.compactSeamTime d p.val.2 p.property)
    have hF : Continuous F := by
      apply Continuous.prodMk
      · exact continuous_fst.comp continuous_subtype_val
      · apply continuous_induced_rng.mpr
        exact (htime.comp continuous_subtype_val).neg
    have heq : L.domRestrict (signedSeam d A C b) = fun p => Completion.core A (C (F p)) := by
      funext p
      have hp : (p.val.2 : ℝ) ≤ 0 := p.property
      simp [Set.domRestrict, signedSeam, F, hp]
    rw [heq]
    exact (Completion.core_continuous A).comp (hC.comp hF)
  have hRc : ContinuousOn (signedSeam d A C b) R := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let F : R → A × Completion.EndTime := fun p =>
      (b p.val.1, ⟨(p.val.2 : ℝ), p.property⟩)
    have hF : Continuous F := by
      apply Continuous.prodMk
      · exact hb.comp (continuous_fst.comp continuous_subtype_val)
      · apply continuous_induced_rng.mpr
        exact htime.comp continuous_subtype_val
    have heq : R.domRestrict (signedSeam d A C b) = fun p => Completion.endMap A (F p) := by
      funext p
      by_cases hp : (p.val.2 : ℝ) ≤ 0
      · have hz : (p.val.2 : ℝ) = 0 := le_antisymm hp p.property
        have hct : Completion.compactSeamTime d p.val.2 hp = globalCollarTimeZero d :=
          Subtype.ext (by simp [Completion.compactSeamTime, globalCollarTimeZero, hz])
        simp only [Set.domRestrict, signedSeam, hp, dite_eq_left, hct, hzero]
        have he : (⟨(p.val.2 : ℝ), p.property⟩ : Completion.EndTime) = Completion.endTimeZero :=
          Subtype.ext hz
        simpa [F, he] using Completion.core_eq_end_zero A (b p.val.1)
      · simp [Set.domRestrict, signedSeam, hp, F]
    rw [heq]
    exact (Completion.endMap_continuous A).comp hF
  have hu : L ∪ R = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, L, R, Set.mem_ofPred_eq]
    exact le_total _ _
  exact continuousOn_univ.mp (hu ▸ hLc.union_of_isClosed hRc hL hR)

private def negativeSeamTime {K : Representative} (d : ImmersedDisk K)
    (t : CollarTime (globalCollarWidth d)) : Completion.SeamTime d :=
  ⟨-(t : ℝ), by
    have ht := t.property.2
    change -globalCollarWidth d < -(t : ℝ)
    linarith⟩

private theorem negativeSeamTime_continuous {K : Representative} (d : ImmersedDisk K) :
    Continuous (negativeSeamTime d) := by
  apply continuous_induced_rng.mpr
  exact continuous_subtype_val.neg

private def seamEndTime {K : Representative} (d : ImmersedDisk K)
    (t : Completion.EndTime) : Completion.SeamTime d :=
  ⟨(t : ℝ), by
    have hw := (globalCollarWidth_properties d).1
    have ht := t.property
    change 0 ≤ (t : ℝ) at ht
    change -globalCollarWidth d < (t : ℝ)
    linarith⟩

private theorem seamEndTime_continuous {K : Representative} (d : ImmersedDisk K) :
    Continuous (seamEndTime d) := by
  apply continuous_induced_rng.mpr
  exact continuous_subtype_val

private theorem signedSeam_negative {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} (A : Set M)
    (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (p : S × CollarTime (globalCollarWidth d)) :
    signedSeam d A C b (p.1, negativeSeamTime d p.2) = Completion.core A (C p) := by
  have hp : -(p.2 : ℝ) ≤ 0 := neg_nonpos.mpr p.2.property.1
  simp [signedSeam, negativeSeamTime, Completion.compactSeamTime, hp]

private theorem signedSeam_end {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} (A : Set M)
    (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (hzero : ∀ s, C (s, globalCollarTimeZero d) = (b s).val)
    (p : S × Completion.EndTime) :
    signedSeam d A C b (p.1, seamEndTime d p.2) = Completion.endMap A (b p.1, p.2) := by
  by_cases ht : (p.2 : ℝ) = 0
  · have hz : p.2 = Completion.endTimeZero := Subtype.ext ht
    have hc : Completion.compactSeamTime d (seamEndTime d p.2) (by change (p.2 : ℝ) ≤ 0; rw [ht]) =
        globalCollarTimeZero d := Subtype.ext (by change -(p.2 : ℝ) = 0; rw [ht]; simp)
    have hp : ((seamEndTime d p.2 : Completion.SeamTime d) : ℝ) ≤ 0 := by
      change (p.2 : ℝ) ≤ 0
      rw [ht]
    rw [signedSeam, dite_eq_left hp, hc, hzero, Completion.core_eq_end_zero, hz]
  · have hp : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.property (Ne.symm ht)
    have hn : ¬ ((seamEndTime d p.2 : Completion.SeamTime d) : ℝ) ≤ 0 := by
      change ¬ (p.2 : ℝ) ≤ 0
      exact not_le_of_gt hp
    rw [signedSeam, dite_eq_right hn]
    rfl

private theorem signedSeam_isOpenMap {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
    (A : Set M) (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (hC : IsOpenEmbedding C) (hb : IsOpenEmbedding b)
    (hzero : ∀ s, C (s, globalCollarTimeZero d) = (b s).val)
    (hboundary : ∀ p, C p ∈ A ↔ p.2 = globalCollarTimeZero d) :
    IsOpenMap (signedSeam d A C b) := by
  intro U hU
  let F : S × CollarTime (globalCollarWidth d) → S × Completion.SeamTime d :=
    fun p => (p.1, negativeSeamTime d p.2)
  let G : S × Completion.EndTime → S × Completion.SeamTime d :=
    fun p => (p.1, seamEndTime d p.2)
  let B : S × Completion.EndTime → A × Completion.EndTime := Prod.map b id
  have hF : Continuous F := continuous_fst.prodMk ((negativeSeamTime_continuous d).comp continuous_snd)
  have hG : Continuous G := continuous_fst.prodMk ((seamEndTime_continuous d).comp continuous_snd)
  have hB : IsOpenEmbedding B := hb.prodMap IsOpenEmbedding.id
  let q : Completion.Pieces M A → Completion.Attach M A := Quotient.mk (Completion.seamSetoid A)
  have hpre : q ⁻¹' (signedSeam d A C b '' U) =
      (Sum.inl '' (C '' (F ⁻¹' U))) ∪ (Sum.inr '' (B '' (G ⁻¹' U))) := by
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, hUst, heq⟩
      cases x with
      | inl m =>
        by_cases ht : (t : ℝ) ≤ 0
        · have hc : C (s, Completion.compactSeamTime d t ht) = m := by
            apply (core_eq_core_iff A _ _).mp
            simpa [q, Completion.core, signedSeam, ht] using heq
          left
          refine ⟨m, ⟨(s, Completion.compactSeamTime d t ht), ?_, hc⟩, rfl⟩
          have htime : negativeSeamTime d (Completion.compactSeamTime d t ht) = t :=
            Subtype.ext (by simp [negativeSeamTime, Completion.compactSeamTime])
          simpa [F, htime] using hUst
        · have he : Completion.core A m = Completion.endMap A
              (b s, ⟨(t : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
            simpa [q, Completion.core, signedSeam, ht] using heq.symm
          have hz := ((core_eq_end_iff A _ _).mp he).2
          have hz' : (t : ℝ) = 0 := congrArg Subtype.val hz
          have hp : 0 < (t : ℝ) := lt_of_not_ge ht
          linarith
      | inr p =>
        by_cases ht : (t : ℝ) ≤ 0
        · have he : Completion.core A (C (s, Completion.compactSeamTime d t ht)) =
              Completion.endMap A p := by
            simpa [q, Completion.endMap, signedSeam, ht] using heq
          obtain ⟨hc, hz⟩ := (core_eq_end_iff A _ _).mp he
          have hmem : C (s, Completion.compactSeamTime d t ht) ∈ A := hc.symm ▸ p.1.property
          have hct := (hboundary _).mp hmem
          have htime : (t : ℝ) = 0 := by
            have hh := congrArg Subtype.val hct
            simp [Completion.compactSeamTime, globalCollarTimeZero] at hh
            linarith
          have hbval : (b s).val = p.1.val := by
            change Completion.compactSeamTime d t ht = globalCollarTimeZero d at hct
            rw [hct, hzero] at hc
            exact hc
          have hbp : b s = p.1 := Subtype.ext hbval
          have htp : seamEndTime d p.2 = t := by
            apply Subtype.ext
            have hpt : (p.2 : ℝ) = 0 := congrArg Subtype.val hz
            simpa [seamEndTime] using hpt.trans htime.symm
          right
          refine ⟨p, ⟨(s, p.2), ?_, ?_⟩, rfl⟩
          · simpa [G, htp] using hUst
          · exact Prod.ext hbp rfl
        · let τ : Completion.EndTime := ⟨(t : ℝ), le_of_lt (lt_of_not_ge ht)⟩
          have he : Completion.endMap A (b s, τ) = Completion.endMap A p := by
            simpa [q, Completion.endMap, signedSeam, ht, τ] using heq
          have hp := (end_eq_end_iff A _ _).mp he
          right
          refine ⟨p, ⟨(s, τ), ?_, ?_⟩, rfl⟩
          · have htau : seamEndTime d τ = t := Subtype.ext rfl
            simpa [G, htau] using hUst
          · exact hp
    · rintro (⟨m, ⟨p, hp, rfl⟩, rfl⟩ | ⟨a, ⟨p, hp, rfl⟩, rfl⟩)
      · refine ⟨F p, hp, ?_⟩
        simpa [q, F, Completion.core] using signedSeam_negative d A C b p
      · refine ⟨G p, hp, ?_⟩
        rcases p with ⟨s, t⟩
        exact signedSeam_end d A C b hzero (s, t)
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (q ⁻¹' (signedSeam d A C b '' U))
  rw [hpre]
  exact (isOpenMap_inl _ (hC.isOpenMap _ (hU.preimage hF))).union
    (isOpenMap_inr _ (hB.isOpenMap _ (hU.preimage hG)))

private theorem signedSeam_open {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
    (A : Set M) (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (hC : IsOpenEmbedding C) (hb : IsOpenEmbedding b)
    (hzero : ∀ s, C (s, globalCollarTimeZero d) = (b s).val)
    (hboundary : ∀ p, C p ∈ A ↔ p.2 = globalCollarTimeZero d) :
    IsOpenEmbedding (signedSeam d A C b) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (signedSeam_continuous d A C b hC.continuous hb.continuous hzero)
    (signedSeam_injective d A C b hC hb)
    (signedSeam_isOpenMap d A C b hC hb hzero hboundary)

private theorem outer_collar_boundary {K : Representative} (d : ImmersedDisk K)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalOuterCollar d p ∈ Completion.AmbientBoundary d ↔ p.2 = globalCollarTimeZero d := by
  change (𝓡∂ 4).IsBoundaryPoint (globalOuterCollar d p) ↔ _
  rw [globalOuterCollar_boundary_iff_zero]
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg Subtype.val h

private theorem outer_source_collar_boundary {K : Representative} (d : ImmersedDisk K)
    (p : Circle × CollarTime (globalCollarWidth d)) :
    restrictedOuterSourceCollar d p ∈ Completion.SourceBoundary d ↔ p.2 = globalCollarTimeZero d := by
  have hpre := globalProperTransform_boundary_preimage d
  have hcollar := globalProperTransform_outer_collar d p
  have hb : restrictedOuterSourceCollar d p ∈ Completion.SourceBoundary d ↔
      globalOuterCollar d (K p.1, p.2) ∈ Completion.AmbientBoundary d := by
    change restrictedOuterSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
    rw [← hpre]
    change globalProperTransform d (restrictedOuterSourceCollar d p) ∈ Completion.AmbientBoundary d ↔
        globalOuterCollar d (K p.1, p.2) ∈ Completion.AmbientBoundary d
    rw [hcollar]
  rw [hb]
  exact outer_collar_boundary d (K p.1, p.2)

private theorem inner_collar_boundary {K : Representative} (d : ImmersedDisk K)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalInnerCollar d p ∈ Completion.AmbientBoundary d ↔ p.2 = globalCollarTimeZero d := by
  change (𝓡∂ 4).IsBoundaryPoint (globalInnerCollar d p) ↔ _
  rw [globalInnerCollar_boundary_iff_zero]
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg Subtype.val h

private theorem inner_source_collar_boundary {K : Representative} (d : ImmersedDisk K)
    (p : Circle × CollarTime (globalCollarWidth d)) :
    restrictedInnerSourceCollar d p ∈ Completion.SourceBoundary d ↔ p.2 = globalCollarTimeZero d := by
  have hpre := globalProperTransform_boundary_preimage d
  have hcollar := globalProperTransform_inner_collar d p
  have hb : restrictedInnerSourceCollar d p ∈ Completion.SourceBoundary d ↔
      globalInnerCollar d (unknotRepresentative p.1, p.2) ∈ Completion.AmbientBoundary d := by
    change restrictedInnerSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
    rw [← hpre]
    change globalProperTransform d (restrictedInnerSourceCollar d p) ∈ Completion.AmbientBoundary d ↔
        globalInnerCollar d (unknotRepresentative p.1, p.2) ∈ Completion.AmbientBoundary d
    rw [hcollar]
  rw [hb]
  exact inner_collar_boundary d (unknotRepresentative p.1, p.2)

theorem completion_seam_open_embeddings :
    ∀ {K : Representative} (d : ImmersedDisk K), IsOpenEmbedding (Completion.outerSeam d) ∧ IsOpenEmbedding (Completion.innerSeam d) ∧ IsOpenEmbedding (Completion.outerSurfaceSeam d) ∧ IsOpenEmbedding (Completion.innerSurfaceSeam d) := by
  intro K d
  constructor
  · convert signedSeam_open d (Completion.AmbientBoundary d) (globalOuterCollar d)
      (Completion.outerBoundary d) (globalOuterCollar_isOpenEmbedding d) (outer_boundary_open d)
      (fun _ => rfl) (outer_collar_boundary d) using 1
    rfl
  constructor
  · convert signedSeam_open d (Completion.AmbientBoundary d) (globalInnerCollar d)
      (Completion.innerBoundary d) (globalInnerCollar_isOpenEmbedding d) (inner_boundary_open d)
      (fun _ => rfl) (inner_collar_boundary d) using 1
    rfl
  constructor
  · convert signedSeam_open d (Completion.SourceBoundary d) (restrictedOuterSourceCollar d)
      (Completion.outerSourceBoundary d) (restrictedOuterSourceCollar_isOpenEmbedding d)
      (outer_source_boundary_open d) (restrictedOuterSourceCollar_zero d)
      (outer_source_collar_boundary d) using 1
    rfl
  · convert signedSeam_open d (Completion.SourceBoundary d) (restrictedInnerSourceCollar d)
      (Completion.innerSourceBoundary d) (restrictedInnerSourceCollar_isOpenEmbedding d)
      (inner_source_boundary_open d) (restrictedInnerSourceCollar_zero d)
      (inner_source_collar_boundary d) using 1
    rfl

private theorem outer_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (t : Completion.EndTime) :
    Completion.outerSeam d (s, seamEndTime d t) =
      Completion.ambientEnd d (Completion.outerBoundary d s, t) := by
  change signedSeam d (Completion.AmbientBoundary d) (globalOuterCollar d)
    (Completion.outerBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.AmbientBoundary d) (globalOuterCollar d)
    (Completion.outerBoundary d) (fun _ => rfl) (s, t)

private theorem inner_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (t : Completion.EndTime) :
    Completion.innerSeam d (s, seamEndTime d t) =
      Completion.ambientEnd d (Completion.innerBoundary d s, t) := by
  change signedSeam d (Completion.AmbientBoundary d) (globalInnerCollar d)
    (Completion.innerBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.AmbientBoundary d) (globalInnerCollar d)
    (Completion.innerBoundary d) (fun _ => rfl) (s, t)

private theorem outerSurface_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : Circle) (t : Completion.EndTime) :
    Completion.outerSurfaceSeam d (s, seamEndTime d t) =
      Completion.surfaceEnd d (Completion.outerSourceBoundary d s, t) := by
  change signedSeam d (Completion.SourceBoundary d) (restrictedOuterSourceCollar d)
    (Completion.outerSourceBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.SourceBoundary d) (restrictedOuterSourceCollar d)
    (Completion.outerSourceBoundary d) (restrictedOuterSourceCollar_zero d) (s, t)

private theorem innerSurface_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : Circle) (t : Completion.EndTime) :
    Completion.innerSurfaceSeam d (s, seamEndTime d t) =
      Completion.surfaceEnd d (Completion.innerSourceBoundary d s, t) := by
  change signedSeam d (Completion.SourceBoundary d) (restrictedInnerSourceCollar d)
    (Completion.innerSourceBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.SourceBoundary d) (restrictedInnerSourceCollar d)
    (Completion.innerSourceBoundary d) (restrictedInnerSourceCollar_zero d) (s, t)

private def positiveSeamTime {K : Representative} (d : ImmersedDisk K)
    (t : Completion.PositiveTime) : Completion.SeamTime d :=
  ⟨t.val, by
    have hw := (globalCollarWidth_properties d).1
    have ht := t.property
    change (0 : ℝ) < t.val at ht
    change -globalCollarWidth d < t.val
    linarith⟩

private theorem positiveSeamTime_open {K : Representative} (d : ImmersedDisk K) :
    IsOpenEmbedding (positiveSeamTime d) := by
  apply IsOpenEmbedding.of_comp (positiveSeamTime d)
    ((isOpen_Ioi : IsOpen (Ioi (-globalCollarWidth d))).isOpenEmbedding_subtypeVal)
  change IsOpenEmbedding ((↑) : Completion.PositiveTime → ℝ)
  exact (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).isOpenEmbedding_subtypeVal

private theorem positive_ends_from_seams {K : Representative} (d : ImmersedDisk K)
    (h₁ : IsOpenEmbedding (Completion.outerSeam d))
    (h₂ : IsOpenEmbedding (Completion.innerSeam d))
    (h₃ : IsOpenEmbedding (Completion.outerSurfaceSeam d))
    (h₄ : IsOpenEmbedding (Completion.innerSurfaceSeam d)) :
    IsOpenEmbedding (Completion.outerOpenEnd d) ∧
    IsOpenEmbedding (Completion.innerOpenEnd d) ∧
    IsOpenEmbedding (Completion.outerOpenSurfaceEnd d) ∧
    IsOpenEmbedding (Completion.innerOpenSurfaceEnd d) := by
  have htime := positiveSeamTime_open d
  constructor
  · convert h₁.comp (IsOpenEmbedding.id.prodMap htime) using 1
    funext p
    have hp : (0 : ℝ) < p.2.val := p.2.property
    simp [Completion.outerSeam, Completion.outerOpenEnd,
      positiveSeamTime, Completion.positiveTimeToEndTime, not_le_of_gt hp]
  constructor
  · convert h₂.comp (IsOpenEmbedding.id.prodMap htime) using 1
    funext p
    have hp : (0 : ℝ) < p.2.val := p.2.property
    simp [Completion.innerSeam, Completion.innerOpenEnd,
      positiveSeamTime, Completion.positiveTimeToEndTime, not_le_of_gt hp]
  constructor
  · convert h₃.comp (IsOpenEmbedding.id.prodMap htime) using 1
    funext p
    have hp : (0 : ℝ) < p.2.val := p.2.property
    simp [Completion.outerSurfaceSeam, Completion.outerOpenSurfaceEnd,
      positiveSeamTime, Completion.positiveTimeToEndTime, not_le_of_gt hp]
  · convert h₄.comp (IsOpenEmbedding.id.prodMap htime) using 1
    funext p
    have hp : (0 : ℝ) < p.2.val := p.2.property
    simp [Completion.innerSurfaceSeam, Completion.innerOpenSurfaceEnd,
      positiveSeamTime, Completion.positiveTimeToEndTime, not_le_of_gt hp]

run_cmd do let e ← IO.getStderr; e.putStrLn "B74:POSITIVE_ENDS:NOT_PASS"; e.flush

theorem completion_positive_end_open_embeddings :
    ∀ {K : Representative} (d : ImmersedDisk K), IsOpenEmbedding (Completion.outerOpenEnd d) ∧ IsOpenEmbedding (Completion.innerOpenEnd d) ∧ IsOpenEmbedding (Completion.outerOpenSurfaceEnd d) ∧ IsOpenEmbedding (Completion.innerOpenSurfaceEnd d) := by
  intro K d
  rcases completion_seam_open_embeddings d with ⟨h₁, h₂, h₃, h₄⟩
  exact positive_ends_from_seams d h₁ h₂ h₃ h₄

run_cmd do let e ← IO.getStderr; e.putStrLn "B74:COVER:NOT_PASS"; e.flush

theorem completion_chart_cover :
    ∀ {K : Representative} (d : ImmersedDisk K), (∀ q : Completion.Ambient d, (∃ p : GlobalBlowup d, p ∉ Completion.AmbientBoundary d ∧ Completion.ambientCore d p = q) ∨ q ∈ range (Completion.outerSeam d) ∨ q ∈ range (Completion.innerSeam d)) ∧ (∀ q : Completion.Surface d, (∃ p : PuncturedSource d, p ∉ Completion.SourceBoundary d ∧ Completion.surfaceCore d p = q) ∨ q ∈ range (Completion.outerSurfaceSeam d) ∨ q ∈ range (Completion.innerSurfaceSeam d)) := by
  intro K d
  constructor
  · apply chart_cover_from_representatives (Completion.AmbientBoundary d)
      (Completion.outerBoundary d) (Completion.innerBoundary d)
      (Completion.outerSeam d) (Completion.innerSeam d) (ambient_boundary_cover d)
    · intro s
      refine ⟨(s, seamEndTime d Completion.endTimeZero), ?_⟩
      rw [outer_seam_end]
      exact (Completion.core_eq_end_zero _ _).symm
    · intro s
      refine ⟨(s, seamEndTime d Completion.endTimeZero), ?_⟩
      rw [inner_seam_end]
      exact (Completion.core_eq_end_zero _ _).symm
    · intro s t
      exact ⟨(s, seamEndTime d t), outer_seam_end d s t⟩
    · intro s t
      exact ⟨(s, seamEndTime d t), inner_seam_end d s t⟩
  · apply chart_cover_from_representatives (Completion.SourceBoundary d)
      (Completion.outerSourceBoundary d) (Completion.innerSourceBoundary d)
      (Completion.outerSurfaceSeam d) (Completion.innerSurfaceSeam d) (source_boundary_cover d)
    · intro s
      refine ⟨(s, seamEndTime d Completion.endTimeZero), ?_⟩
      rw [outerSurface_seam_end]
      exact (Completion.core_eq_end_zero _ _).symm
    · intro s
      refine ⟨(s, seamEndTime d Completion.endTimeZero), ?_⟩
      rw [innerSurface_seam_end]
      exact (Completion.core_eq_end_zero _ _).symm
    · intro s t
      exact ⟨(s, seamEndTime d t), outerSurface_seam_end d s t⟩
    · intro s t
      exact ⟨(s, seamEndTime d t), innerSurface_seam_end d s t⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B74:WHOLE:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B74:SOURCE_EOF:NOT_PASS"; e.flush
-- Unregistered, uncompiled draft. No Lean execution or proof PASS is claimed.
end KnotHolonomy.ProofExecution20261113.CompletionSeamTopology





