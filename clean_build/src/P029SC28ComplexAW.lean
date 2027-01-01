import P029SC28IndependentForm

/-! Complex-coefficient Alexander–Whitney identities for the exact original
PD12 cap operation.  The face calculation is the original DG01 proof with
coefficient object ccCoeff; it works for every actual complex cochain, without
assuming it is a rational cochain multiplied by one scalar. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap
open DG01 DG01.RationalCap

abbrev awCChains (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex CurrentCoefficients.ccCoeff
abbrev complexAW (X : TopCat.{0}) (p q : ℕ)
    (A : (awCChains X).X p ⟶ CurrentCoefficients.ccCoeff) :
    (awCChains X).X (p+q) ⟶ (awCChains X).X q := PD12.actualComplexAWChains X p q A

@[reassoc] theorem complexAW_simplex (X : TopCat.{0}) (p q : ℕ)
    (A : (awCChains X).X p ⟶ CurrentCoefficients.ccCoeff) (s : simplex X (p+q)) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ complexAW X p q A =
    (TopCat.toSSet.obj X).ιChainComplex (awFaces X p q s).1 ≫ A ≫
      (TopCat.toSSet.obj X).ιChainComplex (awFaces X p q s).2 :=
  PD12.actualComplexAWChains_simplex X p q A s

def awTerm (X : TopCat.{0}) {n p q : ℕ} (A : ((awCChains X)).X p ⟶ CurrentCoefficients.ccCoeff) (s : simplex X n)
    (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) : CurrentCoefficients.ccCoeff ⟶ ((awCChains X)).X q :=
  (TopCat.toSSet.obj X).ιChainComplex (awSelect X f s) ≫ A ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X g s)

theorem awInputBoundary_terms (X : TopCat.{0}) (p q : ℕ) (A : ((awCChains X)).X p ⟶ CurrentCoefficients.ccCoeff)
    (s : simplex X (p+q+1)) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ ((awCChains X)).d (p+q+1) (p+q) ≫ complexAW X p q A =
    ∑ i : Fin (p+q+2), ((-1:ℤ)^i.val) • awTerm X A s (awFront p q ≫ SimplexCategory.δ i)
      (awBack p q ≫ SimplexCategory.δ i) := by
  rw [← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.zsmul_comp,complexAW_simplex]
  change _ • ((TopCat.toSSet.obj X).ιChainComplex
    (awSelect X (awFront p q) (awSelect X (SimplexCategory.δ i) s)) ≫ A ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X (awBack p q) (awSelect X (SimplexCategory.δ i) s))) = _
  rw [awSelect_comp,awSelect_comp]
  rfl

theorem awOutputBoundary_terms (X : TopCat.{0}) (p q : ℕ) (A : ((awCChains X)).X p ⟶ CurrentCoefficients.ccCoeff)
    (s : simplex X (p+(q+1))) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ complexAW X p (q+1) A ≫ ((awCChains X)).d (q+1) q =
    ∑ i : Fin (q+2), ((-1:ℤ)^i.val) • awTerm X A s (awFront p (q+1))
      (SimplexCategory.δ i ≫ awBack p (q+1)) := by
  rw [complexAW_simplex_assoc,SSet.ιChainComplex_d]
  simp only [Preadditive.comp_sum,Preadditive.comp_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  change _ • ((TopCat.toSSet.obj X).ιChainComplex (awSelect X (awFront p (q+1)) s) ≫ A ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X (SimplexCategory.δ i) (awSelect X (awBack p (q+1)) s))) = _
  rw [awSelect_comp]
  rfl

theorem awCochainBoundary_terms (X : TopCat.{0}) (p q : ℕ) (A : ((awCChains X)).X p ⟶ CurrentCoefficients.ccCoeff)
    (s : simplex X ((p+1)+q)) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ complexAW X (p+1) q (((awCChains X)).d (p+1) p ≫ A) =
    ∑ i : Fin (p+2), ((-1:ℤ)^i.val) • awTerm X A s (SimplexCategory.δ i ≫ awFront (p+1) q)
      (awBack (p+1) q) := by
  rw [complexAW_simplex]
  simp only [← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp,Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i _
  change _ • (((TopCat.toSSet.obj X).ιChainComplex (awSelect X (SimplexCategory.δ i) (awSelect X (awFront (p+1) q) s)) ≫ A) ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X (awBack (p+1) q) s)) = _
  rw [awSelect_comp,Category.assoc]
  rfl


theorem awLeibniz21 (X : TopCat.{0}) (A : ((awCChains X)).X 2 ⟶ CurrentCoefficients.ccCoeff) :
    ((awCChains X)).d 4 3 ≫ complexAW X 2 1 A =
    complexAW X 3 1 (((awCChains X)).d 3 2 ≫ A) +
      (complexAW X 2 2 A ≫ ((awCChains X)).d 2 1) := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_add,awInputBoundary_terms X 2 1,awCochainBoundary_terms X 2 1,awOutputBoundary_terms X 2 1]
  have h0 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (0 : Fin 5)) = awTerm X A s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (1 : Fin 5)) = awTerm X A s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (2 : Fin 5)) = awTerm X A s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (3 : Fin 5)) = awTerm X A s (awFront 2 2) (SimplexCategory.δ (1 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (4 : Fin 5)) = awTerm X A s (awFront 2 2) (SimplexCategory.δ (2 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : awTerm X A s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 1) (awBack 3 1) = awTerm X A s (awFront 2 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5]
  abel


theorem awLeibniz22 (X : TopCat.{0}) (A : ((awCChains X)).X 2 ⟶ CurrentCoefficients.ccCoeff) :
    ((awCChains X)).d 5 4 ≫ complexAW X 2 2 A =
    complexAW X 3 2 (((awCChains X)).d 3 2 ≫ A) +
      (complexAW X 2 3 A ≫ ((awCChains X)).d 3 2) := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_add,awInputBoundary_terms X 2 2,awCochainBoundary_terms X 2 2,awOutputBoundary_terms X 2 2]
  have h0 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (0 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (0 : Fin 6)) = awTerm X A s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (1 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (1 : Fin 6)) = awTerm X A s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (2 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (2 : Fin 6)) = awTerm X A s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (3 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (3 : Fin 6)) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (4 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (4 : Fin 6)) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (5 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (5 : Fin 6)) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : awTerm X A s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 2) (awBack 3 2) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6]
  abel

theorem awLeibniz12 (X : TopCat.{0}) (A : ((awCChains X)).X 1 ⟶ CurrentCoefficients.ccCoeff) :
    ((awCChains X)).d 4 3 ≫ complexAW X 1 2 A =
    complexAW X 2 2 (((awCChains X)).d 2 1 ≫ A) -
      (complexAW X 1 3 A ≫ ((awCChains X)).d 3 2) := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_sub,awInputBoundary_terms X 1 2,awCochainBoundary_terms X 1 2,awOutputBoundary_terms X 1 2]
  have h0 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (0 : Fin 5)) = awTerm X A s (SimplexCategory.δ (0 : Fin 3) ≫ awFront 2 2) (awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (1 : Fin 5)) = awTerm X A s (SimplexCategory.δ (1 : Fin 3) ≫ awFront 2 2) (awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (2 : Fin 5)) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (3 : Fin 5)) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (4 : Fin 5)) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : awTerm X A s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 2) (awBack 2 2) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5]
  abel



end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.ComplexCap
