import CT01SigmaEulerMVLinear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalH2MV

/-- Actual MV gives an isomorphism at H2 when the actual overlap has vanishing
H2 and H1. Both exact triples use the original rational singular maps. -/
theorem mvG_H2_isIso {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    (zI2 : IsZero (HC ↥(U ∩ V) 2)) (zI1 : IsZero (HC ↥(U ∩ V) 1)) :
    IsIso (mvG U V 2) := by
  have exact2 := TopCat.mayerVietoris_exact₂ rationalCoefficient ho hp hu 2
  have exact3 := TopCat.mayerVietoris_exact₃ rationalCoefficient ho hp hu 2 1 rfl
  letI : Mono (mvG U V 2) := exact2.mono_g (zI2.eq_zero_of_src _)
  letI : Epi (mvG U V 2) := exact3.epi_f (zI1.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

/-- Removing a zero cap summand preserves the literal retained inclusion. -/
def leftBiprodIso (A B : ModuleCat ℚ) (zB : IsZero B) : A ≅ A ⊞ B where
  hom := biprod.inl
  inv := biprod.fst
  hom_inv_id := by simp
  inv_hom_id := by
    apply biprod.hom_ext
    · simp
    · simp [zB.eq_zero_of_tgt (biprod.snd : A ⊞ B ⟶ B)]

/-- The retained inclusion induces the actual full H2 rational isomorphism. -/
def retainedH2Iso {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    (zV2 : IsZero (HC V 2))
    (zI2 : IsZero (HC ↥(U ∩ V) 2)) (zI1 : IsZero (HC ↥(U ∩ V) 1)) :
    HC U 2 ≅ HC X 2 := by
  letI : IsIso (mvG (X := X) U V 2) := mvG_H2_isIso ho hp hu zI2 zI1
  exact leftBiprodIso (HC U 2) (HC V 2) zV2 ≪≫ asIso (mvG U V 2)

theorem retainedH2Iso_hom {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    (zV2 : IsZero (HC V 2))
    (zI2 : IsZero (HC ↥(U ∩ V) 2)) (zI1 : IsZero (HC ↥(U ∩ V) 1)) :
    (retainedH2Iso ho hp hu zV2 zI2 zI1).hom = biprod.inl ≫ mvG U V 2 := rfl

/-- The iso's forward map is the literal singular map of the retained
open-subspace inclusion, rather than an abstract equality of dimensions. -/
theorem retainedH2Iso_literal_hom {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    (zV2 : IsZero (HC V 2))
    (zI2 : IsZero (HC ↥(U ∩ V) 2)) (zI1 : IsZero (HC ↥(U ∩ V) 1)) :
    (retainedH2Iso ho hp hu zV2 zI2 zI1).hom =
      hmap 2 (ContinuousMap.subtypeVal U) := by
  rw [retainedH2Iso_hom]
  exact SSet.inl_mayerVietorisFromBiprod rationalCoefficient _ _ 2

/-- Finiteness and exact dimension are transported by the actual H2 iso. -/
theorem retainedH2_finite_rank {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    (zV2 : IsZero (HC V 2))
    (zI2 : IsZero (HC ↥(U ∩ V) 2)) (zI1 : IsZero (HC ↥(U ∩ V) 1))
    [Module.Finite ℚ (HC U 2)] :
    Module.Finite ℚ (HC X 2) ∧
      Module.finrank ℚ (HC X 2) = Module.finrank ℚ (HC U 2) := by
  let e := (retainedH2Iso ho hp hu zV2 zI2 zI1).toLinearEquiv
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, e.finrank_eq.symm⟩

#print axioms retainedH2Iso
#print axioms retainedH2_finite_rank
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalH2MV
