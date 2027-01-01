import PD081057CochainQuotientProbe
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

abbrev relativeCochains (Y : TopCat.{0}) (A : Set Y) := dualQ (subsetPair Y A)
abbrev relativeChains (Y : TopCat.{0}) (A : Set Y) :=
  ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff)

def actualCoclass (Y : TopCat.{0}) (A : Set Y) (p : ℕ)
    (a : (relativeChains Y A).X p ⟶ coeff)
    (ha : (relativeChains Y A).d (p+1) p ≫ a = 0) : (relativeCochains Y A).homology p :=
  ((relativeCochains Y A).homologyπ p).hom
    ((relativeCochains Y A).moduleCatCyclesMk a (p+1) (by simp) ha)

theorem actualCoclass_representatives (Y : TopCat.{0}) (A : Set Y) (p : ℕ)
    (z : (relativeCochains Y A).homology p) :
    ∃ a : (relativeChains Y A).X p ⟶ coeff,
      ∃ ha : (relativeChains Y A).d (p+1) p ≫ a = 0, actualCoclass Y A p a ha = z :=
  (relativeCochains Y A).exists_homologyπ_moduleCatCyclesMk_eq (p+1) (by simp) z

/-- Equality in the original cohomology quotient supplies precisely PD03's
unaugmented representative relation, including the genuine degree-zero case. -/
theorem actualCoclass_equivalent (Y : TopCat.{0}) (A : Set Y) (p : ℕ)
    (a b : (relativeChains Y A).X p ⟶ coeff)
    (ha : (relativeChains Y A).d (p+1) p ≫ a = 0)
    (hb : (relativeChains Y A).d (p+1) p ≫ b = 0)
    (h : actualCoclass Y A p a ha = actualCoclass Y A p b hb) :
    CochainEquivalent (relativeChains Y A) p a b := by
  cases p with
  | zero =>
    obtain ⟨ell,he⟩ := ((relativeCochains Y A).moduleCat_homologyπ_eq_iff
      (n:=0) (m:=0) (by simp) _ _).mp h
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at he
    have hz : (relativeCochains Y A).d 0 0 = 0 :=
      (relativeCochains Y A).shape 0 0 (by simp)
    rw [hz] at he
    change (0 : (relativeChains Y A).X 0 ⟶ coeff) = a-b at he
    exact sub_eq_zero.mp he.symm
  | succ p =>
    obtain ⟨ell,he⟩ := ((relativeCochains Y A).moduleCat_homologyπ_eq_iff
      (n:=p+1) (m:=p) (by simp) _ _).mp h
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at he
    change (relativeChains Y A).d (p+1) p ≫ ell = a-b at he
    refine ⟨-ell,?_⟩
    rw [Preadditive.comp_neg,he]
    abel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
