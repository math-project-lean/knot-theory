import P029SC28ComplexCap

/-! Linearity of the independently defined actual complex cap on cohomology. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap
open DG01

theorem aw_add (X : TopCat.{0}) (p q : ℕ)
    (A B : (awCChains X).X p ⟶ CurrentCoefficients.ccCoeff) :
    complexAW X p q (A+B) = complexAW X p q A + complexAW X p q B := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_add]
  simp only [complexAW_simplex, Preadditive.add_comp, Preadditive.comp_add]

theorem aw_smul (X : TopCat.{0}) (p q : ℕ) (c : ℂ)
    (A : (awCChains X).X p ⟶ CurrentCoefficients.ccCoeff) :
    complexAW X p q (c • A) = c • complexAW X p q A := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  simp only [Linear.comp_smul, complexAW_simplex, Linear.smul_comp]

theorem relAW_add (P : TopPair.{0}) (p q : ℕ)
    (A B : (relC P).X p ⟶ CurrentCoefficients.ccCoeff) :
    relativeAW P p q (A+B) = relativeAW P p q A + relativeAW P p q B := by
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  simp only [Preadditive.comp_add, relativeAW_π, aw_add]

theorem relAW_smul (P : TopPair.{0}) (p q : ℕ) (c : ℂ)
    (A : (relC P).X p ⟶ CurrentCoefficients.ccCoeff) :
    relativeAW P p q (c • A) = c • relativeAW P p q A := by
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  simp only [Linear.comp_smul, relativeAW_π, aw_smul]

theorem relCoclass_add (P : TopPair.{0}) (a b : (dualC P).X 2)
    (ha : ((dualC P).d 2 3).hom a = 0) (hb : ((dualC P).d 2 3).hom b = 0) :
    relCoclass P (a+b) (by rw [map_add, ha, hb, add_zero]) =
      relCoclass P a ha + relCoclass P b hb := by
  unfold relCoclass
  rw [← map_add ((dualC P).homologyπ 2).hom]
  congr 1
  apply (dualC P).moduleCat_iCycles_injective 2
  simp only [map_add, HomologicalComplex.iCycles_moduleCatCyclesMk]

theorem relCoclass_smul (P : TopPair.{0}) (c : ℂ) (a : (dualC P).X 2)
    (ha : ((dualC P).d 2 3).hom a = 0) :
    relCoclass P (c • a) (by rw [map_smul, ha, smul_zero]) =
      c • relCoclass P a ha := by
  unfold relCoclass
  rw [← map_smul ((dualC P).homologyπ 2).hom]
  congr 1
  apply (dualC P).moduleCat_iCycles_injective 2
  simp only [map_smul, HomologicalComplex.iCycles_moduleCatCyclesMk]

theorem capped_add (P : TopPair.{0}) (a b : (dualC P).X 2)
    (ha : ((dualC P).d 2 3).hom a = 0) (hb : ((dualC P).d 2 3).hom b = 0)
    (z : (relC P).X 4) (hz : ((relC P).d 4 3).hom z = 0) :
    capped P (a+b) (by rw [map_add, ha, hb, add_zero]) z hz =
      capped P a ha z hz + capped P b hb z hz := by
  unfold capped cyclass
  rw [← map_add ((awCChains P.right).homologyπ 2).hom]
  congr 1
  apply (awCChains P.right).moduleCat_iCycles_injective 2
  simp only [map_add, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact ConcreteCategory.congr_hom (relAW_add P 2 2 a b) z

theorem capped_smul (P : TopPair.{0}) (c : ℂ) (a : (dualC P).X 2)
    (ha : ((dualC P).d 2 3).hom a = 0)
    (z : (relC P).X 4) (hz : ((relC P).d 4 3).hom z = 0) :
    capped P (c • a) (by rw [map_smul, ha, smul_zero]) z hz =
      c • capped P a ha z hz := by
  unfold capped cyclass
  rw [← map_smul ((awCChains P.right).homologyπ 2).hom]
  congr 1
  apply (awCChains P.right).moduleCat_iCycles_injective 2
  simp only [map_smul, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact ConcreteCategory.congr_hom (relAW_smul P 2 2 c a) z

/-- The cap operation at a fixed relative four-class is complex linear on
the exact original relative singular cohomology. -/
def capH24Linear (P : TopPair.{0}) (Z : (relC P).homology 4) :
    (dualC P).homology 2 →ₗ[ℂ] (awCChains P.right).homology 2 where
  toFun A := capH24 P A Z
  map_add' A B := by
    obtain ⟨a, ha, rfl⟩ := (dualC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
    obtain ⟨b, hb, rfl⟩ := (dualC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) B
    obtain ⟨z, hz, rfl⟩ := (relC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z
    change capH24 P (relCoclass P a ha + relCoclass P b hb) (relCy4 P z hz) =
      capH24 P (relCoclass P a ha) (relCy4 P z hz) + capH24 P (relCoclass P b hb) (relCy4 P z hz)
    rw [← relCoclass_add, capH24_representatives, capH24_representatives,
      capH24_representatives, capped_add]
  map_smul' c A := by
    obtain ⟨a, ha, rfl⟩ := (dualC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
    obtain ⟨z, hz, rfl⟩ := (relC P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z
    change capH24 P (c • relCoclass P a ha) (relCy4 P z hz) =
      c • capH24 P (relCoclass P a ha) (relCy4 P z hz)
    rw [← relCoclass_smul, capH24_representatives, capH24_representatives, capped_smul]

theorem capH24Linear_apply (P : TopPair.{0}) (A : (dualC P).homology 2)
    (Z : (relC P).homology 4) : capH24Linear P Z A = capH24 P A Z := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap

