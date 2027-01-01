/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The product-pair naturality and fibre-extensionality proof below is adapted
from the exact d2083f0f1dd2136d02467ba36efbbe1af612e89c source
TauCeti/AlgebraicTopology/Cohomology/ProdThomPair.lean.
This SOURCE-owned specialization replaces the general UCT hypothesis by the
proved rational injectivity and does not choose any fibre generator.
-/
import KnotHolonomy.ContractRevision20261109.SourceRationalRelativeKronecker
import TauCeti.AlgebraicTopology.Singular.ProdThomPair
import TauCeti.AlgebraicTopology.Singular.Reduced
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
noncomputable section

open CategoryTheory Limits Module AlgebraicTopology

universe w

namespace KnotHolonomy.ContractRevision20261109.SourceRationalProductThom
open TauCeti SourceRationalRelativeKronecker

variable (R M : ModuleCat.{w} ℚ)
  (B : Type w) [TopologicalSpace B] {B' : Type w} [TopologicalSpace B']
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The relative Kronecker map of the Thom pair of a product bundle is bijective up to the rank,
since the relative homology vanishes below it. -/
private theorem singularKronecker_prodThomPair_bijective  {n : ℕ}
    (hn : n ≤ finrank ℝ F) :
    Function.Bijective ((prodThomPair B F).singularKronecker (R := R) (M := M) ℚ n) :=
  (rationalRelativeKroneckerEquiv (prodThomPair B F) R M n).bijective


/-- **The relative cohomology of the Thom pair of a product bundle vanishes below the rank**:
`Hⁿ(B × F, B × (F ∖ {0}); R, M) = 0` for `n < dim F`. -/
theorem isZero_singularCohomology_prodThomPair  {n : ℕ}
    (hn : n < finrank ℝ F) :
    IsZero ((prodThomPair B F).singularCohomology R ℚ M n) :=
  (ModuleCat.isZero_iff_subsingleton).2 ⟨fun a b => by
    have h := isZero_singularHomology_prodThomPair R B F hn
    exact (rationalRelativeCohomology_eq_zero_of_isZero _ R M n h a).trans
      (rationalRelativeCohomology_eq_zero_of_isZero _ R M n h b).symm⟩


/-- **The top relative cohomology of the Thom pair of a product bundle**: for `F` of dimension
`r`, `Hʳ(B × F, B × (F ∖ {0}); R, M) ≃ₗ[ℚ] (H₀(B; R) ⟶ M)`. A class goes to its evaluation on
`Hᵣ(B × F, B × (F ∖ {0}); R)`, read on `H₀(B; R)` through
`TauCeti.prodThomPairSingularHomologyIso`. -/
def prodThomPairSingularCohomologyEquiv :
    (prodThomPair B F).singularCohomology R ℚ M (finrank ℝ F) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{w} ℚ) 0).obj R).obj (TopCat.of B) ⟶ M) :=
  (LinearEquiv.ofBijective _ (singularKronecker_prodThomPair_bijective R M B F le_rfl)).trans
    (Linear.homCongr ℚ (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)) (Iso.refl M))

/-- `TauCeti.prodThomPairSingularCohomologyEquiv` evaluates a class on relative homology and reads
the result on `H₀(B; R)`. -/
theorem prodThomPairSingularCohomologyEquiv_apply
    (u : (prodThomPair B F).singularCohomology R ℚ M (finrank ℝ F)) :
    prodThomPairSingularCohomologyEquiv R M B F u =
      (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)).inv ≫
        (prodThomPair B F).singularKronecker ℚ _ u := by
  simp [prodThomPairSingularCohomologyEquiv, Linear.homCongr_apply]

variable {B F} in
/-- Evaluating a class on relative homology and reading the result on `H₀(B; R)` is natural in
continuous maps of the base, for any `k`-linear structure on `ModuleCat k`. -/
private theorem prodThomPairSingularHomologyIso_inv_comp_singularKronecker_naturality
     (g : C(B, B'))
    (u : (prodThomPair B' F).singularCohomology R ℚ M (finrank ℝ F)) :
    (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)).inv ≫
        (prodThomPair B F).singularKronecker ℚ _
          (TopPair.singularCohomologyMap (prodThomPairMap F g) _ u) =
      ((singularHomologyFunctor (ModuleCat.{w} ℚ) 0).obj R).map (TopCat.ofHom g) ≫
        (prodThomPairSingularHomologyIso R B' F 0 (finrank ℝ F)).inv ≫
          (prodThomPair B' F).singularKronecker ℚ _ u := by
  rw [TopPair.singularKronecker_naturality, Iso.inv_comp_eq,
    ← prodThomPairSingularHomologyIso_hom_naturality_assoc R B F g 0 (finrank ℝ F),
    Iso.hom_inv_id_assoc]

variable {B F} in
/-- The identification `Hʳ(B × F, B × (F ∖ {0}); R, M) ≃ₗ[ℚ] (H₀(B; R) ⟶ M)` is natural in
continuous maps of the base. -/
theorem prodThomPairSingularCohomologyEquiv_naturality (g : C(B, B'))
    (u : (prodThomPair B' F).singularCohomology R ℚ M (finrank ℝ F)) :
    prodThomPairSingularCohomologyEquiv R M B F
        (TopPair.singularCohomologyMap (prodThomPairMap F g) _ u) =
      ((singularHomologyFunctor (ModuleCat.{w} ℚ) 0).obj R).map (TopCat.ofHom g) ≫
        prodThomPairSingularCohomologyEquiv R M B' F u := by
  rw [prodThomPairSingularCohomologyEquiv_apply, prodThomPairSingularCohomologyEquiv_apply]
  exact prodThomPairSingularHomologyIso_inv_comp_singularKronecker_naturality R M g u

variable {R M B F} in
/-- **Classes in the top degree are determined on the fibres**: two classes of
`Hʳ(B × F, B × (F ∖ {0}); R, M)`, `r = dim F`, whose restrictions to the fibre pair
`(F, F ∖ {0})` over every point of `B` agree, are equal. -/
theorem singularCohomology_prodThomPair_ext 
    {u v : (prodThomPair B F).singularCohomology R ℚ M (finrank ℝ F)}
    (h : ∀ b, TopPair.singularCohomologyMap (prodThomPairFiberMap F b) _ u =
      TopPair.singularCohomologyMap (prodThomPairFiberMap F b) _ v) : u = v := by
  -- Compare the evaluations of `u` and `v` on relative homology, read on `H₀(B; R)`.
  refine (singularKronecker_prodThomPair_bijective R M B F le_rfl).1 ((cancel_epi
    (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)).inv).1
      (singularHomology₀_hom_ext R fun b ↦ ?_))
  -- The fibre over `b` is the Thom pair over a point, mapped in by the constant map at `b`.
  let c : C(PUnit.{w + 1}, B) := ContinuousMap.const _ b
  have hc : prodThomPairFiberMap F PUnit.unit ≫ prodThomPairMap F c = prodThomPairFiberMap F b :=
    prodThomPairFiberMap_comp_prodThomPairMap F _ c
  have hb := congrArg (TopPair.singularCohomologyMap (R := R) (k := ℚ) (M := M)
    (prodThomPairPUnitSnd F) _) (h b)
  simp only [← hc, ← ConcreteCategory.comp_apply, ← Category.assoc,
    ← TopPair.singularCohomologyMap_comp,
    prodThomPairPUnitSnd_comp_prodThomPairFiberMap, Category.id_comp] at hb
  have hb' := congrArg (fun x ↦ (prodThomPairSingularHomologyIso R PUnit F 0 (finrank ℝ F)).inv ≫
    (prodThomPair PUnit F).singularKronecker ℚ _ x) hb
  rw [prodThomPairSingularHomologyIso_inv_comp_singularKronecker_naturality,
    prodThomPairSingularHomologyIso_inv_comp_singularKronecker_naturality] at hb'
  have hpt : singularHomology₀Section R (X := TopCat.of PUnit.{w + 1}) PUnit.unit ≫
      ((singularHomologyFunctor (ModuleCat.{w} ℚ) 0).obj R).map (TopCat.ofHom c) =
        singularHomology₀Section R b :=
    singularHomology₀Section_naturality R (TopCat.ofHom c) PUnit.unit
  rw [← hpt, Category.assoc, Category.assoc, hb']

end KnotHolonomy.ContractRevision20261109.SourceRationalProductThom

end
