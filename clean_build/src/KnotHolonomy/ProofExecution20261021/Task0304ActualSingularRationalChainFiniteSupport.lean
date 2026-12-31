import KnotHolonomy.Geometry.SurfaceHomology
import Mathlib.Algebra.Category.ModuleCat.Products

noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial DirectSum
open KnotHolonomy.Geometry.SurfaceHomology

theorem actual_singular_rational_chain_finite_support
    (X : TopCat.{u}) (n : ℕ)
    (c : ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      rationalCoefficient.{u}).obj X).X n)) :
    let S : SSet.{u} := TopCat.toSSet.obj X
    ∃ (s : Finset (S _⦋n⦌)) (a : (S _⦋n⦌) → ULift.{u} ℚ),
      c = ∑ σ ∈ s,
        (S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (a σ) := by
  classical
  let S : SSet.{u} := TopCat.toSSet.obj X
  let I : Type u := S _⦋n⦌
  let Z : I → ModuleCat.{u} ℚ := fun _ => rationalCoefficient.{u}
  change ((∐ Z : ModuleCat.{u} ℚ) : Type u) at c
  change ∃ (s : Finset I) (a : I → ULift.{u} ℚ),
    c = ∑ σ ∈ s,
      (S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (a σ)
  let e : ∐ Z ≅ ModuleCat.of ℚ (⨁ σ : I, Z σ) :=
    ModuleCat.coprodIsoDirectSum Z
  let d : ⨁ σ : I, Z σ := e.hom.hom c
  have hgen (σ : I) (r : ULift.{u} ℚ) :
      e.inv.hom (DirectSum.of (fun i : I => Z i) σ r) =
        (S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom r := by
    have h := ModuleCat.lof_coprodIsoDirectSum_inv Z σ
    have hr := congrArg (fun f : Z σ ⟶ ∐ Z => f.hom r) h
    change e.inv.hom (DirectSum.lof ℚ I (fun i => Z i) σ r) =
      (Sigma.ι Z σ).hom r at hr
    change e.inv.hom (DirectSum.of (fun i : I => Z i) σ r) =
      (Sigma.ι Z σ).hom r
    simpa only [DirectSum.lof_eq_of] using hr
  refine ⟨d.support, (fun σ => d σ), ?_⟩
  calc
    c = e.inv.hom d := (ModuleCat.inv_hom_apply e c).symm
    _ = ∑ σ ∈ d.support,
        e.inv.hom (DirectSum.of (fun i : I => Z i) σ (d σ)) := by
      simpa only [map_sum] using
        (congrArg e.inv.hom (DirectSum.sum_support_of d)).symm
    _ = ∑ σ ∈ d.support,
        (S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (d σ) := by
      exact Finset.sum_congr rfl (fun σ _ => hgen σ (d σ))
