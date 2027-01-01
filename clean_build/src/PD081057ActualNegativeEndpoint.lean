import PD081057OriginalOpenCofinalBoundary
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

private def integerOrdinaryX (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i : ℤ) :
    ModuleCat.{0} ℚ :=
  if 0 ≤ i then C.X i.toNat else (HasZeroObject.zero' (ModuleCat.{0} ℚ)).zero

private def integerOrdinaryD (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i j : ℤ) :
    integerOrdinaryX C i ⟶ integerOrdinaryX C j :=
  if hi : 0 ≤ i then
    if hj : 0 ≤ j then
      eqToHom (show integerOrdinaryX C i = C.X i.toNat from ite_eq_left hi) ≫
        C.d i.toNat j.toNat ≫
        eqToHom (show integerOrdinaryX C j = C.X j.toNat from ite_eq_left hj).symm
    else 0
  else 0

/-- Integer grading of the original ordinary chains. Negative objects are
zero; in nonnegative degrees it is the same original chain with only
degree-index equalities. No augmentation and no reindexing of degree −1 as 0. -/
def actualIntegerOrdinaryChains (Y : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} ℚ) ℤ where
  X := integerOrdinaryX (awQChains Y)
  d := integerOrdinaryD (awQChains Y)
  shape := by
    intro i j hn
    by_cases hi : 0 ≤ i
    · by_cases hj : 0 ≤ j
      · have hn' : ¬ (ComplexShape.down ℕ).Rel i.toNat j.toNat := by
          intro he
          apply hn
          change j + 1 = i
          change j.toNat + 1 = i.toNat at he
          omega
        simp [integerOrdinaryD, hi, hj, (awQChains Y).shape i.toNat j.toNat hn']
      · simp [integerOrdinaryD, hi, hj]
    · simp [integerOrdinaryD, hi]
  d_comp_d' := by
    intro i j k _hij _hjk
    by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j <;> by_cases hk : 0 ≤ k <;>
      simp [integerOrdinaryD, hi, hj, hk, Category.assoc]

/-- This is the literal original object in each nonnegative degree. -/
def actualIntegerOrdinaryDegreeIso (Y : TopCat.{0}) (i : ℕ) :
    (actualIntegerOrdinaryChains Y).X (i : ℤ) ≅ (awQChains Y).X i :=
  eqToIso (by simp [actualIntegerOrdinaryChains, integerOrdinaryX])

/-- The nonnegative differential still has the original awQChains owner. -/
theorem actual_integer_ordinary_nonnegative_d (Y : TopCat.{0}) (i j : ℕ) :
    (actualIntegerOrdinaryChains Y).d (i : ℤ) (j : ℤ) ≫
      (actualIntegerOrdinaryDegreeIso Y j).hom =
    (actualIntegerOrdinaryDegreeIso Y i).hom ≫ (awQChains Y).d i j := by
  simp [actualIntegerOrdinaryChains, actualIntegerOrdinaryDegreeIso, integerOrdinaryD,
    integerOrdinaryX]

/-- Actual homology of the same ordinary complex in the genuinely negative
degree. This is zero because the middle chain object is zero, not because
ordinary H₀ vanishes. -/
theorem actual_integer_ordinary_negative_homology_isZero (Y : TopCat.{0}) (i : ℤ)
    (hi : i < 0) : IsZero ((actualIntegerOrdinaryChains Y).homology i) := by
  have hx : IsZero ((actualIntegerOrdinaryChains Y).X i) := by
    change IsZero (integerOrdinaryX (awQChains Y) i)
    rw [integerOrdinaryX, ite_eq_right (not_le.mpr hi)]
    exact isZero_zero _
  exact (HomologicalComplex.ExactAt.of_isZero hx).isZero_homology

/-- In the original intersection carrier any connecting and cap maps with
target the exact degree −1 object agree automatically. In particular neither
can be replaced by a map into natural-degree-zero homology. -/
theorem actual_ordinary_minus_one_targets_agree (Y : TopCat.{0}) (U V : Set Y)
    (A : ModuleCat.{0} ℚ)
    (f g : A ⟶ (actualIntegerOrdinaryChains (subsetPair Y (U ∩ V)).left).homology (-1)) :
    f = g :=
  (actual_integer_ordinary_negative_homology_isZero (subsetPair Y (U ∩ V)).left
    (-1) (by decide)).eq_of_tgt f g

#print axioms actual_integer_ordinary_nonnegative_d
#print axioms actual_integer_ordinary_negative_homology_isZero
#print axioms actual_ordinary_minus_one_targets_agree

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
