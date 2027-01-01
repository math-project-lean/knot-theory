/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The positive-determinant homotopy below adapts the explicit proof in
TauCeti/AlgebraicTopology/Singular/LocalHomology/Linear.lean, commit
d2083f0f1dd2136d02467ba36efbbe1af612e89c, to actual relative cohomology.
It does not use the public sphere generator or its reflection sign.
-/
import KnotHolonomy.ContractRevision20261109.SourceRationalThomFiniteGluing
import TauCeti.Analysis.Normed.Operator.PositiveDeterminant
import TauCeti.Topology.VectorBundle.Orientation.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Bundle CategoryTheory Set
open scoped Topology

universe w

namespace KnotHolonomy.ContractRevision20261109.SourcePositiveLinearCohomology

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {R M : ModuleCat.{w} ℚ}

/-- The actual pair map of a positive-determinant endomorphism acts as the
identity on relative cohomology, by a nonzero-preserving linear homotopy. -/
theorem positive_linear_relativeCohomology
    (f : F →L[ℝ] F) (hf : Set.MapsTo f ({0}ᶜ : Set F) {0}ᶜ)
    (hdet : 0 < f.det) (k : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := ℚ) (M := M)
      (TopPair.ofSubsetMap (TopCat.ofHom (f : C(F,F))) hf) k = 𝟙 _ := by
  obtain ⟨γ, hγ, hγ0, hγ1, hγdet⟩ := f.exists_contDiff_det_pos hdet
  let H : ContinuousMap.Homotopy (ContinuousMap.id F) (f : C(F,F)) :=
    { toFun p := γ p.1 p.2
      continuous_toFun :=
        (hγ.continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
          continuous_snd
      map_zero_left x := by simp [hγ0]
      map_one_left x := by simp [hγ1] }
  have h := (TopPair.ofSubsetHomotopy (g₀ := 𝟙 (TopCat.of F))
    (g₁ := TopCat.ofHom (f : C(F,F))) (B := ({0}ᶜ : Set F))
    (B' := ({0}ᶜ : Set F)) H fun τ _ hx ↦
      ((γ τ).toContinuousLinearEquivOfDetNeZero (hγdet τ).ne').map_ne_zero_iff.2 hx
    ).congr_singularCohomologyMap R ℚ M k
  rw [TopPair.ofSubsetMap_id (X := TopCat.of F) (B := ({0}ᶜ : Set F))
    (fun _ hx ↦ hx), TopPair.singularCohomologyMap_id] at h
  exact h.symm

theorem positive_equiv_relativeCohomology (f : F ≃L[ℝ] F)
    (hdet : 0 < (f : F →L[ℝ] F).det) (k : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := ℚ) (M := M)
      f.complZeroPairIso.hom k = 𝟙 _ := by
  have hpair := ContinuousLinearEquiv.complZeroPairIso_hom f
  have hmap := congrArg (fun (u : TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F) ⟶
      TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)) =>
    TopPair.singularCohomologyMap (R := R) (k := ℚ) (M := M) u k) hpair
  exact hmap.trans (positive_linear_relativeCohomology (R := R) (M := M)
    (f : F →L[ℝ] F) f.mapsTo_compl_zero hdet k)

/-- Two actual fibre identifications with the same orientation reading
pull back every model class equally. No assertion about a negative map is used. -/
theorem same_orientation_fiberClass
    {E : Type w} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (a a' : E ≃L[ℝ] F) (o : Orientation ℝ E ι)
    (h : Orientation.map ι a'.toLinearEquiv o = Orientation.map ι a.toLinearEquiv o)
    {k : ℕ}
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R ℚ M k) :
    TopPair.singularCohomologyMap a'.complZeroPairIso.hom k g =
      TopPair.singularCohomologyMap a.complZeroPairIso.hom k g := by
  have hfix : Orientation.map ι (a.symm.trans a').toLinearEquiv
      (Orientation.map ι a.toLinearEquiv o) = Orientation.map ι a.toLinearEquiv o := by
    change Orientation.map ι (a.toLinearEquiv.symm.trans a'.toLinearEquiv)
      (Orientation.map ι a.toLinearEquiv o) = Orientation.map ι a.toLinearEquiv o
    rw [Orientation.map_trans, ← Orientation.map_symm, Equiv.symm_apply_apply]
    exact h
  have hdet : 0 < ((a.symm.trans a') : F →L[ℝ] F).det :=
    (Orientation.map_eq_iff_det_pos _ _ hι).mp hfix
  have hid := positive_equiv_relativeCohomology (R := R) (M := M)
    (a.symm.trans a') hdet k
  have heq : a.trans (a.symm.trans a') = a' := by
    ext z
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hp := congrArg (fun L => L.complZeroPairIso) heq
  rw [ContinuousLinearEquiv.complZeroPairIso_trans] at hp
  have hh := congrArg Iso.hom hp
  rw [Iso.trans_hom] at hh
  rw [← hh, TopPair.singularCohomologyMap_comp, hid]
  rfl

section Bundle

variable {B : Type w} [TopologicalSpace B] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
  {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
  {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
  {o : Orientation ℝ (E b) ι}

include hι in
/-- Equal orientation readings give literally equal pullbacks of any model
class. Only the positive component of the general linear group is used. -/
theorem positive_trivialization_fiberClass
    (h : e'.mapOrientation ι hb' o = e.mapOrientation ι hb o) {k : ℕ}
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R ℚ M k) :
    TopPair.singularCohomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom k g =
      TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom k g := by
  rw [Bundle.Trivialization.mapOrientation_eq_map_coordChangeL e e' hb hb',
    Orientation.map_eq_iff_det_pos _ _ hι] at h
  have hdet : 0 < (e.coordChangeL ℝ e' b : F →L[ℝ] F).det := h
  have hid := positive_equiv_relativeCohomology (R := R) (M := M)
    (e.coordChangeL ℝ e' b) hdet k
  have heq := e.continuousLinearEquivAt_trans_coordChangeL ℝ e' hb hb'
  have hp := congrArg (fun L => L.complZeroPairIso) heq
  rw [ContinuousLinearEquiv.complZeroPairIso_trans] at hp
  have hh := congrArg Iso.hom hp
  rw [Iso.trans_hom] at hh
  rw [← hh, TopPair.singularCohomologyMap_comp, hid]
  rfl

end Bundle
end KnotHolonomy.ContractRevision20261109.SourcePositiveLinearCohomology
