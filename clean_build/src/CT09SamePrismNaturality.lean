import CT09ActualSignedSeamReadback
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Simplicial unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09SamePrismNaturality

local notation "ℤc" => ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Use the very same topological homotopy for the original retained side
and its boundary restriction. This compares the actual prism operators
before taking homology or inferring any support. -/
theorem actual_CT09_prism_restriction {J U X : Type}
    [TopologicalSpace J] [TopologicalSpace U] [TopologicalSpace X]
    (a : C(J,U)) (f₀ f₁ : C(U,X)) (g₀ g₁ : C(J,X))
    (H : TopCat.Homotopy (TopCat.ofHom f₀) (TopCat.ofHom f₁))
    (K : TopCat.Homotopy (TopCat.ofHom g₀) (TopCat.ofHom g₁))
    (hs : ∀ (u : unitInterval) (b : J), H (u,a b) = K (u,b))
    (p q : ℕ) :
    (((singularChainComplexFunctor (ModuleCat ℤ)).obj ℤc).map (TopCat.ofHom a)).f p ≫
        (H.singularChainComplexFunctorObjMap ℤc).hom p q =
      (K.singularChainComplexFunctorObjMap ℤc).hom p q := by
  have hw : (TopCat.ofHom a ▷ _) ≫ H.h = K.h ≫ 𝟙 (TopCat.of X) := by
    ext z
    change J × ULift.{0} unitInterval at z
    exact hs z.2.down z.1
  have hS : (TopCat.toSSet.map (TopCat.ofHom a) ▷ Δ[1]) ≫ H.toSSet.h =
      K.toSSet.h ≫ 𝟙 (TopCat.toSSet.obj (TopCat.of X)) := by
    simp [TopCat.Homotopy.toSSet, ← whisker_exchange_assoc, ← Functor.map_comp, hw]
  have hN := K.toSSet.chainComplexMap_hom_comm H.toSSet hS ℤc p q
  have hid : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of X))) ℤc = 𝟙 _ :=
    ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj ℤc).map_id _
  rw [hid, HomologicalComplex.id_f, Category.comp_id] at hN
  exact hN

#print axioms actual_CT09_prism_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09SamePrismNaturality
