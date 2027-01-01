import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RelativeLeibniz
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap

theorem aw_sub (X : TopCat.{0}) (p q : ℕ) (A B : (awQChains X).X p ⟶ coeff) :
    rationalAWChains X p q (A-B) = rationalAWChains X p q A - rationalAWChains X p q B := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_sub]
  simp only [rationalAWChains_onSimplex,Preadditive.sub_comp,Preadditive.comp_sub]

@[simp] theorem relAW_zero (P : TopPair.{0}) (p q : ℕ) : relativeAWChains P p q 0 = 0 := by
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  rw [relativeAWChains_π]
  simp

theorem relAW_sub (P : TopPair.{0}) (p q : ℕ) (A B : (relQ P).X p ⟶ coeff) :
    relativeAWChains P p q (A-B) = relativeAWChains P p q A - relativeAWChains P p q B := by
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  simp only [Preadditive.comp_sub,relativeAWChains_π,aw_sub]

theorem cap22_cycle (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (z : (relQ P).X 4) (hz : (relQ P).d 4 3 z = 0) :
    (awQChains P.right).d 2 1 (relativeAWChains P 2 2 a z) = 0 := by
  have h := ConcreteCategory.congr_hom (relLeibniz21 P a) z
  change relativeAWChains P 2 1 a ((relQ P).d 4 3 z) = relativeAWChains P 3 1 ((relQ P).d 3 2 ≫ a) z +
    (awQChains P.right).d 2 1 (relativeAWChains P 2 2 a z) at h
  simpa [ha,hz] using h.symm

theorem cap22_homologous (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0) (c : (relQ P).X 5) :
    (awQChains P.right).d 3 2 (relativeAWChains P 2 3 a c) =
      relativeAWChains P 2 2 a ((relQ P).d 5 4 c) := by
  have h := ConcreteCategory.congr_hom (relLeibniz22 P a) c
  change relativeAWChains P 2 2 a ((relQ P).d 5 4 c) = relativeAWChains P 3 2 ((relQ P).d 3 2 ≫ a) c +
    (awQChains P.right).d 3 2 (relativeAWChains P 2 3 a c) at h
  simpa [ha] using h.symm

theorem cap22_cohomologous (P : TopPair.{0}) (b : (relQ P).X 1 ⟶ coeff)
    (z : (relQ P).X 4) (hz : (relQ P).d 4 3 z = 0) :
    (awQChains P.right).d 3 2 (relativeAWChains P 1 3 b z) =
      relativeAWChains P 2 2 ((relQ P).d 2 1 ≫ b) z := by
  have h := ConcreteCategory.congr_hom (relLeibniz12 P b) z
  change relativeAWChains P 1 2 b ((relQ P).d 4 3 z) = relativeAWChains P 2 2 ((relQ P).d 2 1 ≫ b) z -
    (awQChains P.right).d 3 2 (relativeAWChains P 1 3 b z) at h
  exact (sub_eq_zero.mp (by simpa [hz] using h.symm)).symm
#print axioms cap22_cycle
#print axioms cap22_homologous
#print axioms cap22_cohomologous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
