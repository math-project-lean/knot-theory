import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Homeomorph.Lemmas

/-!
A noncompact injective-neighborhood construction.

The target is paracompact Hausdorff. A local homeomorphism that restricts
to a closed embedding on S is injective on some open neighborhood of S.
There is no compactness assumption on S, no given globally compatible
family of inverse branches, and no assumed injectivity on the desired
neighborhood. The branches are constructed from the local homeomorphism
and the inverse of the closed embedding. Their disagreement is removed
using two locally finite unions of closed sets.

This is a general topological supplier. It does not construct an ambient
map from the actual normal bundle, prove that map locally diffeomorphic,
or preserve inclusion of an entire prescribed end tube after shrinking.
No tangent norm, replacement surface, or geometric compatibility is added.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped Topology

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood.exists_inverse_branch_matching_section,
    `KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood.isClosed_disagreement_of_local_sections,
    `KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood.exists_open_injective_neighborhood_of_closed_section,
    `KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood.exists_open_injective_neighborhood,
    `KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood.isLocalHomeomorph_domRestrict,
    `KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood.exists_open_injective_neighborhood_within
  ] do
    if env.contains name then
      throwError "Noncompact injective-neighborhood declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Each local inverse can be shrunk to agree with the given continuous
section on the actual closed-set parameter. Closedness is not needed in
this first, purely local step. -/
theorem exists_inverse_branch_matching_section {f : X → Y}
    (hf : IsLocalHomeomorph f) {B : Set Y} (g : B → X)
    (hg : Continuous g) (hfg : ∀ b : B, f (g b) = (b : Y)) (b : B) :
    ∃ e : OpenPartialHomeomorph Y X, ∃ V : Set Y,
      IsOpen V ∧ (b : Y) ∈ V ∧ V ⊆ e.source ∧
      (∀ y ∈ V, f (e y) = y) ∧
      (∀ c : B, (c : Y) ∈ V → e c = g c) := by
  let e := hf.localInverseAt (g b)
  have he : (e.symm : X → Y) = f := hf.localInverseAt_symm (g b)
  have hb_source : (b : Y) ∈ e.source := by
    rw [← hfg b]
    exact hf.apply_self_mem_localInverseAt_source
  have hb_target : g b ∈ e.target := hf.self_mem_localInverseAt_target
  have hopen : IsOpen (g ⁻¹' e.target) := e.open_target.preimage hg
  obtain ⟨V, hVopen, hVeq⟩ :=
    (Topology.IsInducing.subtypeVal.isOpen_iff).mp hopen
  have hbV : (b : Y) ∈ V := by
    change b ∈ (Subtype.val : B → Y) ⁻¹' V
    rw [hVeq]
    exact hb_target
  refine ⟨e, e.source ∩ V, e.open_source.inter hVopen,
    ⟨hb_source, hbV⟩, inter_subset_left, ?_, ?_⟩
  · intro y hy
    have h := e.left_inv hy.1
    rw [he] at h
    exact h
  · intro c hc
    have hct : g c ∈ e.target := by
      have hcV : c ∈ (Subtype.val : B → Y) ⁻¹' V := hc.2
      rw [hVeq] at hcV
      exact hcV
    have h := e.right_inv hct
    rw [he, hfg c] at h
    exact h

/-- Two continuous local sections can disagree only on a relatively
closed set, because their equality locus is open for a locally injective
map. A closed domain makes this disagreement set closed in the target. -/
theorem isClosed_disagreement_of_local_sections {f : X → Y}
    (hf : IsLocallyInjective f) {T : Set Y} (hT : IsClosed T)
    {s t : Y → X} (hs : ContinuousOn s T) (ht : ContinuousOn t T)
    (hfs : ∀ y ∈ T, f (s y) = y) (hft : ∀ y ∈ T, f (t y) = y) :
    IsClosed {y : Y | y ∈ T ∧ s y ≠ t y} := by
  have he : f ∘ (T.domRestrict s) = f ∘ (T.domRestrict t) := by
    funext y
    exact (hfs y y.property).trans (hft y y.property).symm
  have hopen : IsOpen {y : T | s y = t y} :=
    hf.isOpen_eqLocus hs.domRestrict ht.domRestrict he
  have hclosed : IsClosed {y : T | s y ≠ t y} := hopen.isClosed_compl
  have himage := hT.isClosedMap_subtype_val _ hclosed
  have himage_eq : (Subtype.val : T → Y) '' {y : T | s y ≠ t y} =
      {y : Y | y ∈ T ∧ s y ≠ t y} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · intro hy
      exact ⟨⟨y, hy.1⟩, hy.2, rfl⟩
  rw [himage_eq] at himage
  exact himage

variable [ParacompactSpace Y] [T2Space Y]

/-- A continuous section over a closed set extends to an injective open
neighborhood of its image. The local inverse branches and all agreement
conditions used below are obtained in the proof, not supplied as inputs. -/
theorem exists_open_injective_neighborhood_of_closed_section {f : X → Y}
    (hf : IsLocalHomeomorph f) {B : Set Y} (hB : IsClosed B)
    (g : B → X) (hg : Continuous g) (hfg : ∀ b : B, f (g b) = (b : Y)) :
    ∃ N : Set X, IsOpen N ∧ range g ⊆ N ∧ Set.InjOn f N := by
  classical
  choose e V hVo hbV hVs hright hmatch using
    fun b : B => exists_inverse_branch_matching_section hf g hg hfg b
  have hBV : B ⊆ ⋃ i : B, V i := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hbV ⟨y, hy⟩⟩
  obtain ⟨R, hRo, hBR, hRf, hRV⟩ := precise_refinement_set hB V hVo hBV
  obtain ⟨U, hBU, hUo, hUK⟩ := exists_subset_iUnion_closure_subset hB hRo
    (fun y _ => hRf.point_finite y) hBR
  let K : B → Set Y := fun i => closure (U i)
  have hKc (i : B) : IsClosed (K i) := isClosed_closure
  have hKf : LocallyFinite K := hRf.subset (fun i => hUK i)
  have hKV (i : B) : K i ⊆ V i := (hUK i).trans (hRV i)
  have hUV (i : B) : U i ⊆ V i := subset_closure.trans (hKV i)
  let D : B → B → Set Y := fun i j =>
    {y | y ∈ K i ∩ K j ∧ e i y ≠ e j y}
  have hDc (i j : B) : IsClosed (D i j) := by
    apply isClosed_disagreement_of_local_sections hf.isLocallyInjective
      ((hKc i).inter (hKc j))
    · exact (e i).continuousOn_toFun.mono (fun y hy => hVs i (hKV i hy.1))
    · exact (e j).continuousOn_toFun.mono (fun y hy => hVs j (hKV j hy.2))
    · intro y hy
      exact hright i y (hKV i hy.1)
    · intro y hy
      exact hright j y (hKV j hy.2)
  have hDleft (i j : B) : D i j ⊆ K i := fun _ hy => hy.1.1
  have hDright (i j : B) : D i j ⊆ K j := fun _ hy => hy.1.2
  let row : B → Set Y := fun i => ⋃ j : B, D i j
  have hrowc (i : B) : IsClosed (row i) :=
    (hKf.subset (fun j => hDright i j)).isClosed_iUnion (hDc i)
  have hrowK (i : B) : row i ⊆ K i := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact hDleft i j hj
  let bad : Set Y := ⋃ i : B, row i
  have hbadc : IsClosed bad := (hKf.subset hrowK).isClosed_iUnion hrowc
  have hBbad : ∀ y ∈ B, y ∉ bad := by
    intro y hy hbad
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
    obtain ⟨j, hij⟩ := mem_iUnion.mp hi
    exact hij.2 ((hmatch i ⟨y, hy⟩ (hKV i hij.1.1)).trans
      (hmatch j ⟨y, hy⟩ (hKV j hij.1.2)).symm)
  let O : Set Y := (⋃ i : B, U i) \ bad
  have hOo : IsOpen O := (isOpen_iUnion hUo).inter hbadc.isOpen_compl
  have hBO : B ⊆ O := fun y hy => ⟨hBU hy, hBbad y hy⟩
  let N : Set X := ⋃ i : B, (e i) '' (O ∩ U i)
  have hNo : IsOpen N := by
    apply isOpen_iUnion
    intro i
    exact (e i).isOpen_image_of_subset_source (hOo.inter (hUo i))
      (fun y hy => hVs i (hUV i hy.2))
  have hNg : range g ⊆ N := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hBU b.property)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    exact ⟨(b : Y), ⟨hBO b.property, hi⟩, hmatch i b (hUV i hi)⟩
  have hinj : Set.InjOn f N := by
    intro x hx x' hx' hxx'
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hx'
    have hyz : y = z := (hright i y (hUV i hy.2)).symm.trans
      (hxx'.trans (hright j z (hUV j hz.2)))
    subst z
    by_contra hne
    apply hy.1.2
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
    exact ⟨⟨subset_closure hy.2, subset_closure hz.2⟩, hne⟩
  exact ⟨N, hNo, hNg, hinj⟩

/-- The noncompact neighborhood theorem. The only embedding hypothesis is
on the original set S, and closedness is required of its actual image.
No closedness, compactness or separation hypothesis on the source is used. -/
theorem exists_open_injective_neighborhood {f : X → Y}
    (hf : IsLocalHomeomorph f) (S : Set X)
    (hS : IsClosedEmbedding (S.domRestrict f)) :
    ∃ N : Set X, IsOpen N ∧ S ⊆ N ∧ Set.InjOn f N := by
  let B : Set Y := range (S.domRestrict f)
  let e : S ≃ₜ B := hS.isEmbedding.toHomeomorph
  let g : B → X := fun b => (e.symm b : X)
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hfg (b : B) : f (g b) = (b : Y) := by
    have h := congrArg (fun y : B => (y : Y)) (e.apply_symm_apply b)
    exact h
  obtain ⟨N, hNo, hgN, hNinj⟩ :=
    exists_open_injective_neighborhood_of_closed_section hf hS.isClosed_range g hg hfg
  refine ⟨N, hNo, ?_, hNinj⟩
  intro x hx
  apply hgN
  refine ⟨e ⟨x, hx⟩, ?_⟩
  exact congrArg (fun y : S => (y : X)) (e.symm_apply_apply ⟨x, hx⟩)

/-- Restriction to an actual open local-homeomorphism domain changes only
the source subtype, not the underlying map. -/
theorem isLocalHomeomorph_domRestrict {f : X → Y} {W : Set X}
    (hW : IsOpen W) (hf : IsLocalHomeomorphOn f W) :
    IsLocalHomeomorph (W.domRestrict f) := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  change IsLocalHomeomorphOn (f ∘ (Subtype.val : W → X)) univ
  exact hf.comp hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    (fun x _ => x.property)

/-- The same construction within any prescribed open domain W. It
shrinks a neighborhood of S inside W; it does not promise a uniform
radius or retention of a whole prescribed end neighborhood. -/
theorem exists_open_injective_neighborhood_within {f : X → Y}
    (S W : Set X) (hW : IsOpen W) (hSW : S ⊆ W)
    (hf : IsLocalHomeomorphOn f W)
    (hS : IsClosedEmbedding (S.domRestrict f)) :
    ∃ N : Set X, IsOpen N ∧ S ⊆ N ∧ N ⊆ W ∧ Set.InjOn f N := by
  let S₀ : Set W := (Subtype.val : W → X) ⁻¹' S
  let e : S₀ ≃ₜ S :=
    { toFun := fun x => ⟨((x : W) : X), x.property⟩
      invFun := fun x => ⟨⟨(x : X), hSW x.property⟩, x.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro x
        apply Subtype.ext
        rfl
      continuous_toFun := by
        exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have h : Continuous (fun x : S => (⟨(x : X), hSW x.property⟩ : W)) :=
          continuous_subtype_val.subtype_mk _
        exact h.subtype_mk _ }
  have hS₀ : IsClosedEmbedding (S₀.domRestrict (W.domRestrict f)) := by
    change IsClosedEmbedding ((S.domRestrict f) ∘ e)
    exact hS.comp e.isClosedEmbedding
  obtain ⟨N₀, hN₀open, hS₀N₀, hN₀inj⟩ :=
    exists_open_injective_neighborhood (isLocalHomeomorph_domRestrict hW hf) S₀ hS₀
  refine ⟨(Subtype.val : W → X) '' N₀,
    hW.isOpenMap_subtype_val _ hN₀open, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hSW hx⟩, hS₀N₀ hx, rfl⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hab
    exact congrArg (Subtype.val : W → X) (hN₀inj ha hb hab)

end KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood

end
