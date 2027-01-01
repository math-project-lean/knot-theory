import PD081057FourCellAnnihilatorV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_sum_cochain_kills (Y : TopCat.{0}) (A B : Set Y) (p : ℕ)
    (a : ((unionSmallPair Y A B).chainComplex coeff).X p ⟶ coeff) :
    (qPush (subsetPair Y A).hom).f p ≫ degreeπ (unionSmallPair Y A B) p ≫ a = 0 ∧
    (qPush (subsetPair Y B).hom).f p ≫ degreeπ (unionSmallPair Y A B) p ≫ a = 0 := by
  have hz : (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f p ≫
      degreeπ (unionSmallPair Y A B) p = 0 := by
    exact congrArg (fun f => f.f p) (nativePairSES (unionSmallPair Y A B)).zero
  constructor
  · rw [← leftDenominator_factor Y A B p,Category.assoc,← Category.assoc _ _ a,hz,zero_comp,comp_zero]
  · rw [← rightDenominator_factor Y A B p,Category.assoc,← Category.assoc _ _ a,hz,zero_comp,comp_zero]

/-- The original SUM quotient cochain caps the fixed four-cell chain into
literal chains on U∩V. The quotient is not replaced by C(Kᶜ∪Lᶜ). -/
theorem actual_four_sum_lift (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff)
    (c : (actualFourCellChains Y K L U V).X (p+q)) :
    ∃ b : (awQChains (subsetPair Y (U ∩ V)).left).X q,
      ((qPush (subsetPair Y (U ∩ V)).hom).f q).hom b =
        (PD01Data.actual.cap Y p q (degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ a)).hom
          (((actualFourCellForget Y K L U V).f (p+q)).hom c) := by
  obtain ⟨hk,hl⟩ := actual_sum_cochain_kills Y Kᶜ Lᶜ p a
  have h := actual_four_annihilator_zero Y K L U V p q
    (degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ a) hk hl
  exact (PD05.pairDegreeProjection_zero_iff
    (TopPair.toSSetPair.obj (subsetPair Y (U ∩ V))) q _).mp
      (ConcreteCategory.congr_hom h c)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
