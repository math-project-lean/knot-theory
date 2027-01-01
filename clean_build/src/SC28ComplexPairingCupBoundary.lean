import SC24FirstCup

/-! Cup boundary identities on the original arbitrary simplicial pair.
The explicit degree-(1,2), (2,1), and (2,2) face cancellations work with
all complex-valued rational cochains, including the AD06 cone homotopy. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open SC20Actual SC22 SC24 DG01

def select (S : SSet.{0}) {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (s : S _⦋n⦌) : S _⦋p⦌ :=
  S.map f.op s

theorem select_comp (S : SSet.{0}) {m n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌)
    (g : ⦋n⦌ ⟶ ⦋m⦌) (s : S _⦋m⦌) : select S f (select S g s) = select S (f ≫ g) s := by
  exact (ConcreteCategory.congr_hom (S.map_comp g.op f.op) s).symm

def cupTerm (S : SSet.{0}) {n p q : ℕ} (A : Cochain S p) (B : Cochain S q)
    (s : S _⦋n⦌) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) : ℂ :=
  simplexValue S p A (select S f s) * simplexValue S q B (select S g s)

theorem simplexValue_boundary (S : SSet.{0}) (k : ℕ) (A : Cochain S k)
    (s : S _⦋k+1⦌) :
    simplexValue S (k+1) ((S.chainComplex rationalCoeff).d (k+1) k ≫ A) s =
      ∑ i : Fin (k+2), ((-1 : ℤ)^i.val) • simplexValue S k A (select S (SimplexCategory.δ i) s) := by
  change ((S.ιChainComplex (R := rationalCoeff) s) ≫
    (S.chainComplex rationalCoeff).d (k+1) k ≫ A).hom (ULift.up (1 : ℚ)) = _
  rw [← Category.assoc, SSet.ιChainComplex_d, sum_comp]
  simp only [zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl



theorem cochain_ext_simplex (S : SSet.{0}) (k : ℕ) (A B : Cochain S k)
    (h : ∀ s, simplexValue S k A s = simplexValue S k B s) : A = B := by
  apply S.chainComplex_hom_ext
  intro s
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  have hr : r = r.down • (ULift.up (1 : ℚ) : rationalCoeff) := by ext; simp
  rw [hr, map_smul, map_smul]
  exact congrArg (fun z => r.down • z) (h s)

theorem cupInputBoundary_terms (S : SSet.{0}) (p q : ℕ)
    (A : Cochain S p) (B : Cochain S q) (s : S _⦋p+q+1⦌) :
    simplexValue S (p+q+1) ((S.chainComplex rationalCoeff).d (p+q+1) (p+q) ≫ awCup S p q A B) s =
    ∑ i : Fin (p+q+2), ((-1 : ℤ)^i.val) •
      cupTerm S A B s (awFront p q ≫ SimplexCategory.δ i) (awBack p q ≫ SimplexCategory.δ i) := by
  rw [simplexValue_boundary]
  apply Finset.sum_congr rfl
  intro i hi
  rw [awCup_simplex]
  change _ • (simplexValue S p A (select S (awFront p q) (select S (SimplexCategory.δ i) s)) *
    simplexValue S q B (select S (awBack p q) (select S (SimplexCategory.δ i) s))) = _
  rw [select_comp, select_comp]
  rfl

theorem cupFirstBoundary_terms (S : SSet.{0}) (p q : ℕ)
    (A : Cochain S p) (B : Cochain S q) (s : S _⦋(p+1)+q⦌) :
    simplexValue S ((p+1)+q)
      (awCup S (p+1) q ((S.chainComplex rationalCoeff).d (p+1) p ≫ A) B) s =
    ∑ i : Fin (p+2), ((-1 : ℤ)^i.val) •
      cupTerm S A B s (SimplexCategory.δ i ≫ awFront (p+1) q) (awBack (p+1) q) := by
  rw [awCup_simplex, simplexValue_boundary, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_mul_assoc]
  change _ • (simplexValue S p A (select S (SimplexCategory.δ i) (select S (awFront (p+1) q) s)) *
    simplexValue S q B (select S (awBack (p+1) q) s)) = _
  rw [select_comp]
  rfl

theorem cupSecondBoundary_terms (S : SSet.{0}) (p q : ℕ)
    (A : Cochain S p) (B : Cochain S q) (s : S _⦋p+(q+1)⦌) :
    simplexValue S (p+(q+1))
      (awCup S p (q+1) A ((S.chainComplex rationalCoeff).d (q+1) q ≫ B)) s =
    ∑ i : Fin (q+2), ((-1 : ℤ)^i.val) •
      cupTerm S A B s (awFront p (q+1)) (SimplexCategory.δ i ≫ awBack p (q+1)) := by
  rw [awCup_simplex, simplexValue_boundary, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_smul_comm]
  change _ • (simplexValue S p A (select S (awFront p (q+1)) s) *
    simplexValue S q B (select S (SimplexCategory.δ i) (select S (awBack p (q+1)) s))) = _
  rw [select_comp]
  rfl


theorem cupLeibniz21 (S : SSet.{0}) (A : Cochain S 2) (B : Cochain S 1) :
    (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 2 1 A B =
    awCup S 3 1 ((S.chainComplex rationalCoeff).d 3 2 ≫ A) B +
      awCup S 2 2 A ((S.chainComplex rationalCoeff).d 2 1 ≫ B) := by
  apply cochain_ext_simplex S 4
  intro s
  change simplexValue S 4 _ s = simplexValue S 4 _ s + simplexValue S 4 _ s
  rw [cupInputBoundary_terms S 2 1, cupFirstBoundary_terms S 2 1, cupSecondBoundary_terms S 2 1]
  have h0 : cupTerm S A B s (awFront 2 1 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (0 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 2 1 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (1 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 2 1 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (2 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 2 1 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (3 : Fin 5)) = cupTerm S A B s (awFront 2 2) (SimplexCategory.δ (1 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 2 1 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (4 : Fin 5)) = cupTerm S A B s (awFront 2 2) (SimplexCategory.δ (2 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 1) (awBack 3 1) = cupTerm S A B s (awFront 2 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5]
  abel


theorem cupLeibniz22 (S : SSet.{0}) (A : Cochain S 2) (B : Cochain S 2) :
    (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 2 2 A B =
    awCup S 3 2 ((S.chainComplex rationalCoeff).d 3 2 ≫ A) B +
      awCup S 2 3 A ((S.chainComplex rationalCoeff).d 3 2 ≫ B) := by
  apply cochain_ext_simplex S 5
  intro s
  change simplexValue S 5 _ s = simplexValue S 5 _ s + simplexValue S 5 _ s
  rw [cupInputBoundary_terms S 2 2, cupFirstBoundary_terms S 2 2, cupSecondBoundary_terms S 2 2]
  have h0 : cupTerm S A B s (awFront 2 2 ≫ SimplexCategory.δ (0 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (0 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 2 2 ≫ SimplexCategory.δ (1 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (1 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 2 2 ≫ SimplexCategory.δ (2 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (2 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 2 2 ≫ SimplexCategory.δ (3 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (3 : Fin 6)) = cupTerm S A B s (awFront 2 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 2 2 ≫ SimplexCategory.δ (4 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (4 : Fin 6)) = cupTerm S A B s (awFront 2 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 2 2 ≫ SimplexCategory.δ (5 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (5 : Fin 6)) = cupTerm S A B s (awFront 2 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 2) (awBack 3 2) = cupTerm S A B s (awFront 2 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6]
  abel


theorem cupLeibniz12 (S : SSet.{0}) (A : Cochain S 1) (B : Cochain S 2) :
    (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 1 2 A B =
    awCup S 2 2 ((S.chainComplex rationalCoeff).d 2 1 ≫ A) B -
      awCup S 1 3 A ((S.chainComplex rationalCoeff).d 3 2 ≫ B) := by
  apply cochain_ext_simplex S 4
  intro s
  change simplexValue S 4 _ s = simplexValue S 4 _ s - simplexValue S 4 _ s
  rw [cupInputBoundary_terms S 1 2, cupFirstBoundary_terms S 1 2, cupSecondBoundary_terms S 1 2]
  have h0 : cupTerm S A B s (awFront 1 2 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (0 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 3) ≫ awFront 2 2) (awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 1 2 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (1 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 3) ≫ awFront 2 2) (awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 1 2 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (2 : Fin 5)) = cupTerm S A B s (awFront 1 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 1 2 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (3 : Fin 5)) = cupTerm S A B s (awFront 1 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 1 2 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (4 : Fin 5)) = cupTerm S A B s (awFront 1 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 2) (awBack 2 2) = cupTerm S A B s (awFront 1 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
