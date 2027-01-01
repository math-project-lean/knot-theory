/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Exact pair geometry and pullback proofs adapted from pinned d2083f0f1dd2136d02467ba36efbbe1af612e89c
TauCeti/Topology/VectorBundle/Thom/Class.lean, sections ThomPairOver and ThomPairOverFiber.
Fibre extensionality is specialized to rational coefficients using our proved
rational Kronecker equivalence. No global Thom class or generator is assumed.
-/
import KnotHolonomy.ContractRevision20261109.SourceRationalProductThom
import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
noncomputable section
open Bundle CategoryTheory CategoryTheory.Limits Module TauCeti
open KnotHolonomy.ContractRevision20261109.SourceRationalRelativeKronecker
open KnotHolonomy.ContractRevision20261109.SourceRationalProductThom
universe w v u
namespace Bundle.Trivialization
section ThomPairOver

variable (R : Type*) [Semiring R] {B : Type w} [TopologicalSpace B] {F : Type w}
  [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
  (e : Trivialization F (π F E)) [e.IsLinear R] {W : Set B} (hW : W ⊆ e.baseSet)

/-- The map of pairs `(E|_W, E₀|_W) ⟶ (W × F, W × (F ∖ {0}))` given by a linear trivialization
whose base set contains `W`. -/
private def sourceThomPairOverHom : thomPairOver F E W ⟶ prodThomPair W F :=
  TopPair.ofHom (TopCat.isoOfHomeo (e.preimageHomeomorph hW)).hom
    (TopCat.ofHom ⟨fun v ↦ ⟨e.preimageHomeomorph hW ⟨v.1, v.2.1⟩, by
      simpa [preimageHomeomorph_apply] using
        (e.snd_apply_ne_zero_iff R (hW v.2.1)).2 (mem_zeroSectionCompl.1 v.2.2)⟩,
      by fun_prop⟩) (by ext; rfl)

/-- Over a subset `W` of the base set of a linear trivialization `e`, the trivialization identifies
the Thom pair `(E|_W, E₀|_W)` of the restriction with the Thom pair `(W × F, W × (F ∖ {0}))` of the
product bundle. -/
def sourceThomPairOverIso : thomPairOver F E W ≅ prodThomPair W F :=
  have : IsIso (TopPair.Hom.fst (e.sourceThomPairOverHom R hW)) := (TopCat.isoOfHomeo _).isIso_hom
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd (e.sourceThomPairOverHom R hW) fun p ↦ by
    let v := (e.preimageHomeomorph hW).symm p.1
    have hv : e.preimageHomeomorph hW v = p.1 := Homeomorph.apply_symm_apply _ _
    refine ⟨⟨v.1, v.2, mem_zeroSectionCompl.2 ((e.snd_apply_ne_zero_iff R (hW v.2)).1 ?_)⟩,
      Subtype.ext hv⟩
    simpa [preimageHomeomorph_apply, ← hv] using p.2
  asIso (e.sourceThomPairOverHom R hW)

@[simp]
theorem sourceThomPairOverIso_hom_fst_apply (v : π F E ⁻¹' W) :
    TopPair.Hom.fst (e.sourceThomPairOverIso R hW).hom v = (⟨v.1.proj, v.2⟩, (e v).2) :=
  e.preimageHomeomorph_apply hW v

@[simp]
theorem sourceThomPairOverIso_hom_snd_apply (v : (thomPairOver F E W).snd) :
    (TopPair.Hom.snd (e.sourceThomPairOverIso R hW).hom v).1 = (⟨v.1.proj, v.2.1⟩, (e v.1).2) :=
  e.preimageHomeomorph_apply hW ⟨v.1, v.2.1⟩

@[simp]
theorem sourceThomPairOverIso_inv_fst_apply (p : W × F) :
    TopPair.Hom.fst (e.sourceThomPairOverIso R hW).inv p = (e.preimageHomeomorph hW).symm p :=
  (e.preimageHomeomorph hW).eq_symm_apply.2
    ((TopPair.proj₁.mapIso (e.sourceThomPairOverIso R hW)).inv_hom_id_apply p)

@[simp]
theorem sourceThomPairOverIso_inv_snd_apply (p : (prodThomPair W F).snd) :
    (TopPair.Hom.snd (e.sourceThomPairOverIso R hW).inv p).1 = (e.preimageHomeomorph hW).symm p.1 :=
  (congrArg Subtype.val ((TopPair.Hom.w_apply (e.sourceThomPairOverIso R hW).inv p).trans
    (e.sourceThomPairOverIso_inv_fst_apply R hW p.1)) :)

end ThomPairOver

section ThomPairOverFiber

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {W : Set B} (hW : W ⊆ e.baseSet)

/-- On the fibre over a point `b ∈ W`, the identification of `(E|_W, E₀|_W)` with the Thom pair of
the product bundle `W × F` is the isomorphism of fibre pairs `(E_b, E_b ∖ {0}) ≅ (F, F ∖ {0})`
given by the trivialization at `b`. -/
@[reassoc]
theorem source_fiberThomPairOverMap_comp_iso_hom {b : B} (hb : b ∈ W) :
    fiberThomPairOverMap F E hb ≫ (e.sourceThomPairOverIso 𝕜 hW).hom =
      (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom ≫
        prodThomPairFiberMap F (⟨b, hb⟩ : W) := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : E b) ↦ ?_)
  -- Both sides send `x : E_b` to `(b, e x)`. The carriers of the pairs agree with `E_b`, `F` and
  -- the subspaces of the total space only up to unfolding, so first split each composite into
  -- its evaluations.
  change TopPair.Hom.fst (e.sourceThomPairOverIso 𝕜 hW).hom
      (TopPair.Hom.fst (fiberThomPairOverMap F E hb) x) =
    TopPair.Hom.fst (prodThomPairFiberMap F (⟨b, hb⟩ : W))
      (TopPair.Hom.fst (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom x)
  rw [fiberThomPairOverMap_fst_apply, sourceThomPairOverIso_hom_fst_apply,
    ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply,
    prodThomPairFiberMap_fst_apply, continuousLinearEquivAt_apply]

include hW in
/-- **Local classes over a trivializing set.** For `W` contained in the base set of a linear
trivialization, every class `g ∈ Hⁿ(F, F ∖ {0})` pulls back, along the trivialization followed by
the projection to the fibre, to a class of `Hⁿ(E|_W, E₀|_W)` whose restriction to the fibre pair
over each `b ∈ W` is the image of `g` under the isomorphism of fibre pairs
`(E_b, E_b ∖ {0}) ≅ (F, F ∖ {0})` given by the trivialization. For `g` a generator in degree
`dim F` these are local Thom classes. -/
theorem source_exists_singularCohomology_thomPairOver_fiber {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    {n : ℕ} (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R k M n) :
    ∃ u : (thomPairOver F E W).singularCohomology R k M n, ∀ b (hb : b ∈ W),
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) n u =
        TopPair.singularCohomologyMap
          (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom n g := by
  -- The projection `(W × F, W × (F ∖ {0})) ⟶ (F, F ∖ {0})` onto the fibre pair.
  let proj : prodThomPair W F ⟶ TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F) :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) fun _ hp ↦ hp
  have hproj (w : W) : prodThomPairFiberMap F w ≫ proj = 𝟙 _ :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
      -- `TopPair.Hom.fst` of a composite is the composite of the `fst` maps only up to unfolding.
      erw [CategoryTheory.comp_apply, prodThomPairFiberMap_fst_apply, TopPair.ofSubsetMap_fst_apply])
  refine ⟨TopPair.singularCohomologyMap ((e.sourceThomPairOverIso 𝕜 hW).hom ≫ proj) n g, fun b hb ↦ ?_⟩
  rw [← TopPair.singularCohomologyMap_comp_apply,
    e.source_fiberThomPairOverMap_comp_iso_hom_assoc 𝕜 hW hb, hproj, Category.comp_id]

end ThomPairOverFiber

section ThomPairOverExt

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet)
  {R' M' : ModuleCat.{w} ℚ}

include hW in
/-- **Classes over a trivializing set in the top degree are determined on the fibres**: for `W`
contained in the base set of a linear trivialization, two classes of
`Hʳ(E|_W, E₀|_W; R, M)`, `r = dim F` and `R` projective, whose restrictions to the fibre pair
`(E_b, E_b ∖ {0})` over every point `b ∈ W` agree, are equal. -/
theorem source_rational_singularCohomology_thomPairOver_ext
    {u v : (thomPairOver F E W).singularCohomology R' ℚ M' (finrank ℝ F)}
    (h : ∀ b (hb : b ∈ W), TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ u =
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ v) : u = v := by
  let φ := e.sourceThomPairOverIso ℝ hW
  have hφ (b : W) : prodThomPairFiberMap F b ≫ φ.inv =
      (e.continuousLinearEquivAt ℝ b (hW b.2)).complZeroPairIso.inv ≫
        fiberThomPairOverMap F E b.2 := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      e.source_fiberThomPairOverMap_comp_iso_hom ℝ hW b.2]
  -- Transport `u` and `v` to the product bundle and compare them there, fibre by fibre.
  have hφu (w : (thomPairOver F E W).singularCohomology R' ℚ M' (finrank ℝ F)) :
      TopPair.singularCohomologyMap φ.hom _ (TopPair.singularCohomologyMap φ.inv _ w) = w := by
    simp [← TopPair.singularCohomologyMap_comp_apply]
  refine (hφu u).symm.trans ((congrArg _ (singularCohomology_prodThomPair_ext fun b ↦ ?_)).trans
    (hφu v))
  simp only [← TopPair.singularCohomologyMap_comp_apply, hφ]
  simp only [TopPair.singularCohomologyMap_comp_apply, h b b.2]

end ThomPairOverExt
end Bundle.Trivialization
end
