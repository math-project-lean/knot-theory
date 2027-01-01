import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09PositiveBallPoint

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap

theorem original_point_class_surjective (X : TopCat.{0}) :
    Function.Surjective (pointH0Class X) := by
  intro a
  obtain ⟨z,hz,h⟩ := (awQChains X).exists_homologyπ_moduleCatCyclesMk_eq
    ((ComplexShape.down ℕ).next 0) rfl a
  exact ⟨z,h⟩

theorem original_point_count_include (X : TopCat.{0}) (p : X) (a : coeff) :
    (rationalH0Count X).hom (pointH0Class X ((includePoint X p).hom a)) = a := by
  rw [pointH0Class_value]
  exact ConcreteCategory.congr_hom (pointCount_simplex X (pointSimplex X p)) a

/-- Every actual zero-dimensional singular class is fixed by its count in an
exhibited contraction. This is a computation on the original chain quotient. -/
theorem original_H0_count_bijective (X : TopCat.{0}) (p : X)
    (H : TopCat.Homotopy (constantEnd X p) (𝟙 X)) :
    Function.Bijective (rationalH0Count X).hom := by
  constructor
  · intro a b he
    obtain ⟨z,rfl⟩ := original_point_class_surjective X a
    obtain ⟨w,rfl⟩ := original_point_class_surjective X b
    rw [pointH0Class_value,pointH0Class_value] at he
    rw [contracted_actual_point X p H z,contracted_actual_point X p H w,he]
  · intro a
    exact ⟨pointH0Class X ((includePoint X p).hom a),original_point_count_include X p a⟩

def original_H0_equiv (X : TopCat.{0}) (p : X)
    (H : TopCat.Homotopy (constantEnd X p) (𝟙 X)) :
    (awQChains X).homology 0 ≃ₗ[ℚ] coeff :=
  LinearEquiv.ofBijective (rationalH0Count X).hom (original_H0_count_bijective X p H)

@[simp] theorem original_H0_equiv_positive_point (X : TopCat.{0}) (p : X)
    (H : TopCat.Homotopy (constantEnd X p) (𝟙 X)) :
    original_H0_equiv X p H (pointH0Class X ((includePoint X p).hom ⟨1⟩)) = ⟨1⟩ :=
  original_point_count_include X p ⟨1⟩

theorem original_contractible_homology_vanish (X : TopCat.{0}) [ContractibleSpace X]
    (k : ℕ) (hk : k ≠ 0) : Subsingleton ((awQChains X).homology k) := by
  have h : IsZero ((awQChains X).homology k) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace coeff X hk
  have hz (a : (awQChains X).homology k) : a = 0 :=
    ConcreteCategory.congr_hom (h.eq_of_src (𝟙 ((awQChains X).homology k)) 0) a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem original_convex_homology_vanish
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hs : Convex ℝ S) (p : S)
    (k : ℕ) (hk : k ≠ 0) :
    Subsingleton ((awQChains (TopCat.of S)).homology k) := by
  letI : ContractibleSpace S := hs.contractibleSpace ⟨p.val,p.property⟩
  exact original_contractible_homology_vanish (TopCat.of S) k hk

def original_convex_H0_equiv
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hs : Convex ℝ S) (p : S) :
    (awQChains (TopCat.of S)).homology 0 ≃ₗ[ℚ] coeff :=
  original_H0_equiv (TopCat.of S) p (convexContraction S hs p)

#print axioms original_H0_count_bijective
#print axioms original_convex_homology_vanish
#print axioms original_H0_equiv_positive_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
