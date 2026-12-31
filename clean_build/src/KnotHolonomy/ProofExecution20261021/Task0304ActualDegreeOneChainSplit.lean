import KnotHolonomy.ProofExecution20261021.Task0304DegreeOneMidpointWordSmallness
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRationalChainFiniteSupport
import KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointFiniteH1Telescope
import KnotHolonomy.ProofExecution20261021.Task0304ActualC0InclusionIntersection
import Mathlib.LinearAlgebra.Span.Basic

/-!
Actual degree-one chains split after one common subdivision depth. The C0 module
import is planned until its existing source is canonically adopted. The global
filling uses the accepted unconditional telescope; no support condition on that
filling, and no cycle condition on the two pieces, is asserted.
-/
noncomputable section

universe u

open CategoryTheory Set
open scoped Simplicial
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Task0304SingularMidpointSimplexGeometry
open KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne
open KnotHolonomy.ProofExecution20261021.Task0304DegreeOneMidpointWordSmallness
open KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointFiniteH1Telescope
open KnotHolonomy.ProofExecution20261021.Task0304ActualC0InclusionIntersection

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualDegreeOneChainSplit

set_option autoImplicit false

/-- Last subdivision prepends one letter to the SAME ordered word. -/
private theorem sd1_power_generator_mem_word_span
    (X : TopCat.{u}) (N : ℕ) (σ : singularSimplex X 1) (a : ULift.{u} ℚ) :
    (End.asHom (End.of (sd1 X) ^ N)).hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ).hom a) ∈
      Submodule.span ℚ
        {v | ∃ w : List Bool, w.length = N ∧
          v = ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u})
            (precompSimplex (wordTop w) σ)).hom a} := by
  classical
  let g (τ : singularSimplex X 1) : (rationalSingularChains X).X 1 :=
    ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) τ).hom a
  let W (n : ℕ) : Set ((rationalSingularChains X).X 1) :=
    {v | ∃ w : List Bool, w.length = n ∧ v = g (precompSimplex (wordTop w) σ)}
  change (End.asHom (End.of (sd1 X) ^ N)).hom (g σ) ∈ Submodule.span ℚ (W N)
  induction N with
  | zero =>
      change g σ ∈ Submodule.span ℚ (W 0)
      apply Submodule.subset_span
      refine ⟨[], rfl, ?_⟩
      simp only [wordTop, precompSimplex_id]
  | succ N ih =>
      let P : Submodule ℚ ((rationalSingularChains X).X 1) :=
        Submodule.span ℚ (W (N + 1))
      have hle : Submodule.span ℚ (W N) ≤ P.comap (sd1 X).hom := by
        apply Submodule.span_le.2
        rintro v ⟨w, hw, rfl⟩
        change (sd1 X).hom (g (precompSimplex (wordTop w) σ)) ∈ P
        have hstep :
            (sd1 X).hom (g (precompSimplex (wordTop w) σ)) =
              g (precompSimplex leftTop (precompSimplex (wordTop w) σ)) +
                g (precompSimplex rightTop (precompSimplex (wordTop w) σ)) := by
          with_unfolding_all
            let i0 : rationalCoefficient.{u} ⟶ (rationalSingularChains X).X 1 :=
              (TopCat.toSSet.obj X).ιChainComplex (precompSimplex (wordTop w) σ)
            let iL : rationalCoefficient.{u} ⟶ (rationalSingularChains X).X 1 :=
              (TopCat.toSSet.obj X).ιChainComplex
                (precompSimplex leftTop (precompSimplex (wordTop w) σ))
            let iR : rationalCoefficient.{u} ⟶ (rationalSingularChains X).X 1 :=
              (TopCat.toSSet.obj X).ιChainComplex
                (precompSimplex rightTop (precompSimplex (wordTop w) σ))
            have hcat : i0 ≫ sd1 X = iL + iR :=
              ι_sd1 X (precompSimplex (wordTop w) σ)
            have hcomp_eval :
                (sd1 X).hom (i0.hom a) = (i0 ≫ sd1 X).hom a := rfl
            have hadd_eval : (iL + iR).hom a = iL.hom a + iR.hom a := rfl
            change (sd1 X).hom (i0.hom a) = iL.hom a + iR.hom a
            exact hcomp_eval.trans
              ((congrArg
                (fun f : rationalCoefficient.{u} ⟶ (rationalSingularChains X).X 1 =>
                  f.hom a)
                hcat).trans hadd_eval)
        rw [hstep]
        apply P.add_mem
        · apply Submodule.subset_span
          refine ⟨false :: w, by simp [hw], ?_⟩
          simp only [wordTop, precompSimplex_comp]
        · apply Submodule.subset_span
          refine ⟨true :: w, by simp [hw], ?_⟩
          simp only [wordTop, precompSimplex_comp]
      change (End.asHom (End.of (sd1 X) ^ (N + 1))).hom (g σ) ∈ P
      rw [pow_succ', End.mul_def]
      exact hle ih

/-- A contained actual simplex lifts into the literal open-set inclusion. -/
private theorem contained_generator_mem_inclusion_range
    (X : TopCat.{u}) (U : Set X) (σ : singularSimplex X 1)
    (hσ : Set.range σ.down ⊆ U) (a : ULift.{u} ℚ) :
    ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ).hom a ∈
      LinearMap.range
        (((rationalSingularChainMap (subtypeInclusion X U)).f 1).hom) := by
  let s : (SimplexCategory.toTop.{u}).obj ⦋1⦌ ⟶ X := σ.down
  let τ : singularSimplex (TopCat.of (U : Set X)) 1 :=
    ULift.up (TopCat.ofHom
      ⟨fun x => ⟨s.hom x, hσ ⟨x, rfl⟩⟩,
        s.hom.continuous.subtype_mk (fun x => hσ ⟨x, rfl⟩)⟩)
  have hτ : (TopCat.toSSet.map (subtypeInclusion X U)).app _ τ = σ := by
    apply ULift.ext
    change
      (τ.down ≫ subtypeInclusion X U :
        (SimplexCategory.toTop.{u}).obj ⦋1⦌ ⟶ X) = s
    exact TopCat.ext (fun x => rfl)
  have hnatural :=
    SSet.ι_chainComplexMap_f
      (X := TopCat.toSSet.obj (TopCat.of (U : Set X)))
      (Y := TopCat.toSSet.obj X)
      (f := TopCat.toSSet.map (subtypeInclusion X U))
      (R := rationalCoefficient.{u}) τ
  rw [hτ] at hnatural
  refine ⟨((TopCat.toSSet.obj (TopCat.of (U : Set X))).ιChainComplex
    (R := rationalCoefficient.{u}) τ).hom a, ?_⟩
  with_unfolding_all
    let j : rationalCoefficient.{u} ⟶
        (rationalSingularChains (TopCat.of (U : Set X))).X 1 :=
      (TopCat.toSSet.obj (TopCat.of (U : Set X))).ιChainComplex τ
    let f : (rationalSingularChains (TopCat.of (U : Set X))).X 1 ⟶
        (rationalSingularChains X).X 1 :=
      (rationalSingularChainMap (subtypeInclusion X U)).f 1
    let k : rationalCoefficient.{u} ⟶ (rationalSingularChains X).X 1 :=
      (TopCat.toSSet.obj X).ιChainComplex σ
    have hcat : j ≫ f = k := hnatural
    have hcomp_eval : f.hom (j.hom a) = (j ≫ f).hom a := rfl
    change f.hom (j.hom a) = k.hom a
    exact hcomp_eval.trans
      (congrArg
        (fun h : rationalCoefficient.{u} ⟶ (rationalSingularChains X).X 1 => h.hom a)
        hcat)

/-- Every actual C1 chain has a subdivided U+V representative and global C2 filling. -/
theorem actual_sd1_power_split_global_boundary
    (X : TopCat.{u}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ)
    (c : (rationalSingularChains X).X 1) :
    let iU := (rationalSingularChainMap (subtypeInclusion X U)).f 1
    let iV := (rationalSingularChainMap (subtypeInclusion X V)).f 1
    ∃ (N : ℕ)
      (cU : (rationalSingularChains (TopCat.of (U : Set X))).X 1)
      (cV : (rationalSingularChains (TopCat.of (V : Set X))).X 1)
      (T : (rationalSingularChains X).X 2),
      iU.hom cU + iV.hom cV =
        (End.asHom (End.of (sd1 X) ^ N)).hom c ∧
      ((rationalSingularChains X).d 2 1).hom T =
        (iU.hom cU + iV.hom cV) - c := by
  classical
  let S : SSet.{u} := TopCat.toSSet.obj X
  let iU := (rationalSingularChainMap (subtypeInclusion X U)).f 1
  let iV := (rationalSingularChainMap (subtypeInclusion X V)).f 1
  let PU : Submodule ℚ ((rationalSingularChains X).X 1) := LinearMap.range iU.hom
  let PV : Submodule ℚ ((rationalSingularChains X).X 1) := LinearMap.range iV.hom
  obtain ⟨F, a, hc⟩ := actual_singular_rational_chain_finite_support X 1 c
  obtain ⟨N, hN⟩ :=
    finite_family_eventually_midpoint_words_small X U V hU hV hcover F
  have hgen (σ : singularSimplex X 1) (hσ : σ ∈ F) :
      (End.asHom (End.of (sd1 X) ^ N)).hom
        ((S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (a σ)) ∈ PU ⊔ PV := by
    have hspan :
        Submodule.span ℚ
          {v | ∃ w : List Bool, w.length = N ∧
            v = (S.ιChainComplex (R := rationalCoefficient.{u})
              (precompSimplex (wordTop w) σ)).hom (a σ)} ≤ PU ⊔ PV := by
      apply Submodule.span_le.2
      rintro v ⟨w, hw, rfl⟩
      rcases hN σ hσ w hw.ge with hleft | hright
      · exact (show PU ≤ PU ⊔ PV from le_sup_left)
          (contained_generator_mem_inclusion_range X U
            (precompSimplex (wordTop w) σ) hleft (a σ))
      · exact (show PV ≤ PU ⊔ PV from le_sup_right)
          (contained_generator_mem_inclusion_range X V
            (precompSimplex (wordTop w) σ) hright (a σ))
    exact hspan (sd1_power_generator_mem_word_span X N σ (a σ))
  have hsmall : (End.asHom (End.of (sd1 X) ^ N)).hom c ∈ PU ⊔ PV := by
    with_unfolding_all
      let C1 : ModuleCat.{u} ℚ := (rationalSingularChains X).X 1
      let L : C1 →ₗ[ℚ] C1 := (End.asHom (End.of (sd1 X) ^ N)).hom
      let t : (S _⦋1⦌) → C1 :=
        fun σ => (S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (a σ)
      have hc' : c = ∑ σ ∈ F, t σ := hc
      have hmap : L (∑ σ ∈ F, t σ) = ∑ σ ∈ F, L (t σ) :=
        map_sum L t F
      have hsum : L c = ∑ σ ∈ F, L (t σ) :=
        (congrArg L hc').trans hmap
      have hmem : (∑ σ ∈ F, L (t σ)) ∈ PU ⊔ PV :=
        Submodule.sum_mem _ (fun σ hσ => hgen σ hσ)
      change L c ∈ PU ⊔ PV
      exact hsum.symm ▸ hmem
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hsmall
  obtain ⟨cU, hcU⟩ := LinearMap.mem_range.1 hu
  obtain ⟨cV, hcV⟩ := LinearMap.mem_range.1 hv
  have hsplit :
      iU.hom cU + iV.hom cV = (End.asHom (End.of (sd1 X) ^ N)).hom c := by
    rw [hcU, hcV]
    exact huv
  let T : (rationalSingularChains X).X 2 :=
    (∑ k ∈ Finset.range N, End.asHom (End.of (sd1 X) ^ k) ≫ h1 X).hom c
  have hboundary :
      ((rationalSingularChains X).d 2 1).hom T =
        (End.asHom (End.of (sd1 X) ^ N)).hom c - c := by
    simpa only [T, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id, LinearMap.id_apply] using
      congrArg
        (fun f : (rationalSingularChains X).X 1 ⟶ (rationalSingularChains X).X 1 =>
          f.hom c)
        (h1_finite_telescope_boundary X N)
  refine ⟨N, cU, cV, T, hsplit, ?_⟩
  rw [hsplit]
  exact hboundary

end KnotHolonomy.ProofExecution20261021.Task0304ActualDegreeOneChainSplit
