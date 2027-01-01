import SC28ComplexPairingRelativeCup

/-! The finite original degree range: all 25 Alexander–Whitney Leibniz
identities are checked on the literal ordered affine face maps. The same
closedness theorem consequently applies above the geometric dimension. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Preadditive
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 DG01 SC28ComplexPairing

@[simp] theorem awCup_zero_left (S : SSet.{0}) (p q : ℕ) (B : Cochain S q) :
    awCup S p q 0 B = 0 := by
  apply cochain_ext_simplex S (p+q)
  intro s
  rw [awCup_simplex]
  exact zero_mul _

@[simp] theorem awCup_zero_right (S : SSet.{0}) (p q : ℕ) (A : Cochain S p) :
    awCup S p q A 0 = 0 := by
  apply cochain_ext_simplex S (p+q)
  intro s
  rw [awCup_simplex]
  exact mul_zero _

theorem finiteCupLeibniz00 (S : SSet.{0}) (A : Cochain S 0) (B : Cochain S 0) :
    (S.chainComplex rationalCoeff).d 1 0 ≫ awCup S 0 0 A B =
      awCup S 1 0 ((S.chainComplex rationalCoeff).d 1 0 ≫ A) B +
      awCup S 0 1 A ((S.chainComplex rationalCoeff).d 1 0 ≫ B) := by
  apply cochain_ext_simplex S 1
  intro s
  change simplexValue S 1 _ s = simplexValue S 1 _ s + simplexValue S 1 _ s
  rw [cupInputBoundary_terms S 0 0, cupFirstBoundary_terms S 0 0, cupSecondBoundary_terms S 0 0]
  have h0 : cupTerm S A B s (awFront 0 0 ≫ SimplexCategory.δ (0 : Fin 2)) (awBack 0 0 ≫ SimplexCategory.δ (0 : Fin 2)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 2) ≫ awFront 1 0) (awBack 1 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 0 0 ≫ SimplexCategory.δ (1 : Fin 2)) (awBack 0 0 ≫ SimplexCategory.δ (1 : Fin 2)) = cupTerm S A B s (awFront 0 1) (SimplexCategory.δ (1 : Fin 2) ≫ awBack 0 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (1 : Fin 2) ≫ awFront 1 0) (awBack 1 0) =
      cupTerm S A B s (awFront 0 1) (SimplexCategory.δ (0 : Fin 2) ≫ awBack 0 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,hextra]
  abel

theorem finiteCupLeibniz01 (S : SSet.{0}) (A : Cochain S 0) (B : Cochain S 1) :
    (S.chainComplex rationalCoeff).d 2 1 ≫ awCup S 0 1 A B =
      awCup S 1 1 ((S.chainComplex rationalCoeff).d 1 0 ≫ A) B +
      awCup S 0 2 A ((S.chainComplex rationalCoeff).d 2 1 ≫ B) := by
  apply cochain_ext_simplex S 2
  intro s
  change simplexValue S 2 _ s = simplexValue S 2 _ s + simplexValue S 2 _ s
  rw [cupInputBoundary_terms S 0 1, cupFirstBoundary_terms S 0 1, cupSecondBoundary_terms S 0 1]
  have h0 : cupTerm S A B s (awFront 0 1 ≫ SimplexCategory.δ (0 : Fin 3)) (awBack 0 1 ≫ SimplexCategory.δ (0 : Fin 3)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 2) ≫ awFront 1 1) (awBack 1 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 0 1 ≫ SimplexCategory.δ (1 : Fin 3)) (awBack 0 1 ≫ SimplexCategory.δ (1 : Fin 3)) = cupTerm S A B s (awFront 0 2) (SimplexCategory.δ (1 : Fin 3) ≫ awBack 0 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 0 1 ≫ SimplexCategory.δ (2 : Fin 3)) (awBack 0 1 ≫ SimplexCategory.δ (2 : Fin 3)) = cupTerm S A B s (awFront 0 2) (SimplexCategory.δ (2 : Fin 3) ≫ awBack 0 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (1 : Fin 2) ≫ awFront 1 1) (awBack 1 1) =
      cupTerm S A B s (awFront 0 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 0 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,hextra]
  abel

theorem finiteCupLeibniz02 (S : SSet.{0}) (A : Cochain S 0) (B : Cochain S 2) :
    (S.chainComplex rationalCoeff).d 3 2 ≫ awCup S 0 2 A B =
      awCup S 1 2 ((S.chainComplex rationalCoeff).d 1 0 ≫ A) B +
      awCup S 0 3 A ((S.chainComplex rationalCoeff).d 3 2 ≫ B) := by
  apply cochain_ext_simplex S 3
  intro s
  change simplexValue S 3 _ s = simplexValue S 3 _ s + simplexValue S 3 _ s
  rw [cupInputBoundary_terms S 0 2, cupFirstBoundary_terms S 0 2, cupSecondBoundary_terms S 0 2]
  have h0 : cupTerm S A B s (awFront 0 2 ≫ SimplexCategory.δ (0 : Fin 4)) (awBack 0 2 ≫ SimplexCategory.δ (0 : Fin 4)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 2) ≫ awFront 1 2) (awBack 1 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 0 2 ≫ SimplexCategory.δ (1 : Fin 4)) (awBack 0 2 ≫ SimplexCategory.δ (1 : Fin 4)) = cupTerm S A B s (awFront 0 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 0 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 0 2 ≫ SimplexCategory.δ (2 : Fin 4)) (awBack 0 2 ≫ SimplexCategory.δ (2 : Fin 4)) = cupTerm S A B s (awFront 0 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 0 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 0 2 ≫ SimplexCategory.δ (3 : Fin 4)) (awBack 0 2 ≫ SimplexCategory.δ (3 : Fin 4)) = cupTerm S A B s (awFront 0 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 0 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (1 : Fin 2) ≫ awFront 1 2) (awBack 1 2) =
      cupTerm S A B s (awFront 0 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 0 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,hextra]
  abel

theorem finiteCupLeibniz03 (S : SSet.{0}) (A : Cochain S 0) (B : Cochain S 3) :
    (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 0 3 A B =
      awCup S 1 3 ((S.chainComplex rationalCoeff).d 1 0 ≫ A) B +
      awCup S 0 4 A ((S.chainComplex rationalCoeff).d 4 3 ≫ B) := by
  apply cochain_ext_simplex S 4
  intro s
  change simplexValue S 4 _ s = simplexValue S 4 _ s + simplexValue S 4 _ s
  rw [cupInputBoundary_terms S 0 3, cupFirstBoundary_terms S 0 3, cupSecondBoundary_terms S 0 3]
  have h0 : cupTerm S A B s (awFront 0 3 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 0 3 ≫ SimplexCategory.δ (0 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 2) ≫ awFront 1 3) (awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 0 3 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 0 3 ≫ SimplexCategory.δ (1 : Fin 5)) = cupTerm S A B s (awFront 0 4) (SimplexCategory.δ (1 : Fin 5) ≫ awBack 0 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 0 3 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 0 3 ≫ SimplexCategory.δ (2 : Fin 5)) = cupTerm S A B s (awFront 0 4) (SimplexCategory.δ (2 : Fin 5) ≫ awBack 0 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 0 3 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 0 3 ≫ SimplexCategory.δ (3 : Fin 5)) = cupTerm S A B s (awFront 0 4) (SimplexCategory.δ (3 : Fin 5) ≫ awBack 0 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 0 3 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 0 3 ≫ SimplexCategory.δ (4 : Fin 5)) = cupTerm S A B s (awFront 0 4) (SimplexCategory.δ (4 : Fin 5) ≫ awBack 0 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (1 : Fin 2) ≫ awFront 1 3) (awBack 1 3) =
      cupTerm S A B s (awFront 0 4) (SimplexCategory.δ (0 : Fin 5) ≫ awBack 0 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,hextra]
  abel

theorem finiteCupLeibniz04 (S : SSet.{0}) (A : Cochain S 0) (B : Cochain S 4) :
    (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 0 4 A B =
      awCup S 1 4 ((S.chainComplex rationalCoeff).d 1 0 ≫ A) B +
      awCup S 0 5 A ((S.chainComplex rationalCoeff).d 5 4 ≫ B) := by
  apply cochain_ext_simplex S 5
  intro s
  change simplexValue S 5 _ s = simplexValue S 5 _ s + simplexValue S 5 _ s
  rw [cupInputBoundary_terms S 0 4, cupFirstBoundary_terms S 0 4, cupSecondBoundary_terms S 0 4]
  have h0 : cupTerm S A B s (awFront 0 4 ≫ SimplexCategory.δ (0 : Fin 6)) (awBack 0 4 ≫ SimplexCategory.δ (0 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 2) ≫ awFront 1 4) (awBack 1 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 0 4 ≫ SimplexCategory.δ (1 : Fin 6)) (awBack 0 4 ≫ SimplexCategory.δ (1 : Fin 6)) = cupTerm S A B s (awFront 0 5) (SimplexCategory.δ (1 : Fin 6) ≫ awBack 0 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 0 4 ≫ SimplexCategory.δ (2 : Fin 6)) (awBack 0 4 ≫ SimplexCategory.δ (2 : Fin 6)) = cupTerm S A B s (awFront 0 5) (SimplexCategory.δ (2 : Fin 6) ≫ awBack 0 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 0 4 ≫ SimplexCategory.δ (3 : Fin 6)) (awBack 0 4 ≫ SimplexCategory.δ (3 : Fin 6)) = cupTerm S A B s (awFront 0 5) (SimplexCategory.δ (3 : Fin 6) ≫ awBack 0 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 0 4 ≫ SimplexCategory.δ (4 : Fin 6)) (awBack 0 4 ≫ SimplexCategory.δ (4 : Fin 6)) = cupTerm S A B s (awFront 0 5) (SimplexCategory.δ (4 : Fin 6) ≫ awBack 0 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 0 4 ≫ SimplexCategory.δ (5 : Fin 6)) (awBack 0 4 ≫ SimplexCategory.δ (5 : Fin 6)) = cupTerm S A B s (awFront 0 5) (SimplexCategory.δ (5 : Fin 6) ≫ awBack 0 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (1 : Fin 2) ≫ awFront 1 4) (awBack 1 4) =
      cupTerm S A B s (awFront 0 5) (SimplexCategory.δ (0 : Fin 6) ≫ awBack 0 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,hextra]
  abel

theorem finiteCupLeibniz10 (S : SSet.{0}) (A : Cochain S 1) (B : Cochain S 0) :
    (S.chainComplex rationalCoeff).d 2 1 ≫ awCup S 1 0 A B =
      awCup S 2 0 ((S.chainComplex rationalCoeff).d 2 1 ≫ A) B -
      awCup S 1 1 A ((S.chainComplex rationalCoeff).d 1 0 ≫ B) := by
  apply cochain_ext_simplex S 2
  intro s
  change simplexValue S 2 _ s = simplexValue S 2 _ s - simplexValue S 2 _ s
  rw [cupInputBoundary_terms S 1 0, cupFirstBoundary_terms S 1 0, cupSecondBoundary_terms S 1 0]
  have h0 : cupTerm S A B s (awFront 1 0 ≫ SimplexCategory.δ (0 : Fin 3)) (awBack 1 0 ≫ SimplexCategory.δ (0 : Fin 3)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 3) ≫ awFront 2 0) (awBack 2 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 1 0 ≫ SimplexCategory.δ (1 : Fin 3)) (awBack 1 0 ≫ SimplexCategory.δ (1 : Fin 3)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 3) ≫ awFront 2 0) (awBack 2 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 1 0 ≫ SimplexCategory.δ (2 : Fin 3)) (awBack 1 0 ≫ SimplexCategory.δ (2 : Fin 3)) = cupTerm S A B s (awFront 1 1) (SimplexCategory.δ (1 : Fin 2) ≫ awBack 1 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 0) (awBack 2 0) =
      cupTerm S A B s (awFront 1 1) (SimplexCategory.δ (0 : Fin 2) ≫ awBack 1 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,hextra]
  abel

theorem finiteCupLeibniz11 (S : SSet.{0}) (A : Cochain S 1) (B : Cochain S 1) :
    (S.chainComplex rationalCoeff).d 3 2 ≫ awCup S 1 1 A B =
      awCup S 2 1 ((S.chainComplex rationalCoeff).d 2 1 ≫ A) B -
      awCup S 1 2 A ((S.chainComplex rationalCoeff).d 2 1 ≫ B) := by
  apply cochain_ext_simplex S 3
  intro s
  change simplexValue S 3 _ s = simplexValue S 3 _ s - simplexValue S 3 _ s
  rw [cupInputBoundary_terms S 1 1, cupFirstBoundary_terms S 1 1, cupSecondBoundary_terms S 1 1]
  have h0 : cupTerm S A B s (awFront 1 1 ≫ SimplexCategory.δ (0 : Fin 4)) (awBack 1 1 ≫ SimplexCategory.δ (0 : Fin 4)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 3) ≫ awFront 2 1) (awBack 2 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 1 1 ≫ SimplexCategory.δ (1 : Fin 4)) (awBack 1 1 ≫ SimplexCategory.δ (1 : Fin 4)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 3) ≫ awFront 2 1) (awBack 2 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 1 1 ≫ SimplexCategory.δ (2 : Fin 4)) (awBack 1 1 ≫ SimplexCategory.δ (2 : Fin 4)) = cupTerm S A B s (awFront 1 2) (SimplexCategory.δ (1 : Fin 3) ≫ awBack 1 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 1 1 ≫ SimplexCategory.δ (3 : Fin 4)) (awBack 1 1 ≫ SimplexCategory.δ (3 : Fin 4)) = cupTerm S A B s (awFront 1 2) (SimplexCategory.δ (2 : Fin 3) ≫ awBack 1 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 1) (awBack 2 1) =
      cupTerm S A B s (awFront 1 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 1 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,hextra]
  abel

theorem finiteCupLeibniz12 (S : SSet.{0}) (A : Cochain S 1) (B : Cochain S 2) :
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
  have hextra : cupTerm S A B s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 2) (awBack 2 2) =
      cupTerm S A B s (awFront 1 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,hextra]
  abel

theorem finiteCupLeibniz13 (S : SSet.{0}) (A : Cochain S 1) (B : Cochain S 3) :
    (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 1 3 A B =
      awCup S 2 3 ((S.chainComplex rationalCoeff).d 2 1 ≫ A) B -
      awCup S 1 4 A ((S.chainComplex rationalCoeff).d 4 3 ≫ B) := by
  apply cochain_ext_simplex S 5
  intro s
  change simplexValue S 5 _ s = simplexValue S 5 _ s - simplexValue S 5 _ s
  rw [cupInputBoundary_terms S 1 3, cupFirstBoundary_terms S 1 3, cupSecondBoundary_terms S 1 3]
  have h0 : cupTerm S A B s (awFront 1 3 ≫ SimplexCategory.δ (0 : Fin 6)) (awBack 1 3 ≫ SimplexCategory.δ (0 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 3) ≫ awFront 2 3) (awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 1 3 ≫ SimplexCategory.δ (1 : Fin 6)) (awBack 1 3 ≫ SimplexCategory.δ (1 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 3) ≫ awFront 2 3) (awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 1 3 ≫ SimplexCategory.δ (2 : Fin 6)) (awBack 1 3 ≫ SimplexCategory.δ (2 : Fin 6)) = cupTerm S A B s (awFront 1 4) (SimplexCategory.δ (1 : Fin 5) ≫ awBack 1 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 1 3 ≫ SimplexCategory.δ (3 : Fin 6)) (awBack 1 3 ≫ SimplexCategory.δ (3 : Fin 6)) = cupTerm S A B s (awFront 1 4) (SimplexCategory.δ (2 : Fin 5) ≫ awBack 1 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 1 3 ≫ SimplexCategory.δ (4 : Fin 6)) (awBack 1 3 ≫ SimplexCategory.δ (4 : Fin 6)) = cupTerm S A B s (awFront 1 4) (SimplexCategory.δ (3 : Fin 5) ≫ awBack 1 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 1 3 ≫ SimplexCategory.δ (5 : Fin 6)) (awBack 1 3 ≫ SimplexCategory.δ (5 : Fin 6)) = cupTerm S A B s (awFront 1 4) (SimplexCategory.δ (4 : Fin 5) ≫ awBack 1 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 3) (awBack 2 3) =
      cupTerm S A B s (awFront 1 4) (SimplexCategory.δ (0 : Fin 5) ≫ awBack 1 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,hextra]
  abel

theorem finiteCupLeibniz14 (S : SSet.{0}) (A : Cochain S 1) (B : Cochain S 4) :
    (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 1 4 A B =
      awCup S 2 4 ((S.chainComplex rationalCoeff).d 2 1 ≫ A) B -
      awCup S 1 5 A ((S.chainComplex rationalCoeff).d 5 4 ≫ B) := by
  apply cochain_ext_simplex S 6
  intro s
  change simplexValue S 6 _ s = simplexValue S 6 _ s - simplexValue S 6 _ s
  rw [cupInputBoundary_terms S 1 4, cupFirstBoundary_terms S 1 4, cupSecondBoundary_terms S 1 4]
  have h0 : cupTerm S A B s (awFront 1 4 ≫ SimplexCategory.δ (0 : Fin 7)) (awBack 1 4 ≫ SimplexCategory.δ (0 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 3) ≫ awFront 2 4) (awBack 2 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 1 4 ≫ SimplexCategory.δ (1 : Fin 7)) (awBack 1 4 ≫ SimplexCategory.δ (1 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 3) ≫ awFront 2 4) (awBack 2 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 1 4 ≫ SimplexCategory.δ (2 : Fin 7)) (awBack 1 4 ≫ SimplexCategory.δ (2 : Fin 7)) = cupTerm S A B s (awFront 1 5) (SimplexCategory.δ (1 : Fin 6) ≫ awBack 1 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 1 4 ≫ SimplexCategory.δ (3 : Fin 7)) (awBack 1 4 ≫ SimplexCategory.δ (3 : Fin 7)) = cupTerm S A B s (awFront 1 5) (SimplexCategory.δ (2 : Fin 6) ≫ awBack 1 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 1 4 ≫ SimplexCategory.δ (4 : Fin 7)) (awBack 1 4 ≫ SimplexCategory.δ (4 : Fin 7)) = cupTerm S A B s (awFront 1 5) (SimplexCategory.δ (3 : Fin 6) ≫ awBack 1 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 1 4 ≫ SimplexCategory.δ (5 : Fin 7)) (awBack 1 4 ≫ SimplexCategory.δ (5 : Fin 7)) = cupTerm S A B s (awFront 1 5) (SimplexCategory.δ (4 : Fin 6) ≫ awBack 1 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 1 4 ≫ SimplexCategory.δ (6 : Fin 7)) (awBack 1 4 ≫ SimplexCategory.δ (6 : Fin 7)) = cupTerm S A B s (awFront 1 5) (SimplexCategory.δ (5 : Fin 6) ≫ awBack 1 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 4) (awBack 2 4) =
      cupTerm S A B s (awFront 1 5) (SimplexCategory.δ (0 : Fin 6) ≫ awBack 1 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,hextra]
  abel

theorem finiteCupLeibniz20 (S : SSet.{0}) (A : Cochain S 2) (B : Cochain S 0) :
    (S.chainComplex rationalCoeff).d 3 2 ≫ awCup S 2 0 A B =
      awCup S 3 0 ((S.chainComplex rationalCoeff).d 3 2 ≫ A) B +
      awCup S 2 1 A ((S.chainComplex rationalCoeff).d 1 0 ≫ B) := by
  apply cochain_ext_simplex S 3
  intro s
  change simplexValue S 3 _ s = simplexValue S 3 _ s + simplexValue S 3 _ s
  rw [cupInputBoundary_terms S 2 0, cupFirstBoundary_terms S 2 0, cupSecondBoundary_terms S 2 0]
  have h0 : cupTerm S A B s (awFront 2 0 ≫ SimplexCategory.δ (0 : Fin 4)) (awBack 2 0 ≫ SimplexCategory.δ (0 : Fin 4)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 0) (awBack 3 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 2 0 ≫ SimplexCategory.δ (1 : Fin 4)) (awBack 2 0 ≫ SimplexCategory.δ (1 : Fin 4)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 0) (awBack 3 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 2 0 ≫ SimplexCategory.δ (2 : Fin 4)) (awBack 2 0 ≫ SimplexCategory.δ (2 : Fin 4)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 0) (awBack 3 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 2 0 ≫ SimplexCategory.δ (3 : Fin 4)) (awBack 2 0 ≫ SimplexCategory.δ (3 : Fin 4)) = cupTerm S A B s (awFront 2 1) (SimplexCategory.δ (1 : Fin 2) ≫ awBack 2 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 0) (awBack 3 0) =
      cupTerm S A B s (awFront 2 1) (SimplexCategory.δ (0 : Fin 2) ≫ awBack 2 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,hextra]
  abel

theorem finiteCupLeibniz21 (S : SSet.{0}) (A : Cochain S 2) (B : Cochain S 1) :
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
  have hextra : cupTerm S A B s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 1) (awBack 3 1) =
      cupTerm S A B s (awFront 2 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,hextra]
  abel

theorem finiteCupLeibniz22 (S : SSet.{0}) (A : Cochain S 2) (B : Cochain S 2) :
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
  have hextra : cupTerm S A B s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 2) (awBack 3 2) =
      cupTerm S A B s (awFront 2 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,hextra]
  abel

theorem finiteCupLeibniz23 (S : SSet.{0}) (A : Cochain S 2) (B : Cochain S 3) :
    (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 2 3 A B =
      awCup S 3 3 ((S.chainComplex rationalCoeff).d 3 2 ≫ A) B +
      awCup S 2 4 A ((S.chainComplex rationalCoeff).d 4 3 ≫ B) := by
  apply cochain_ext_simplex S 6
  intro s
  change simplexValue S 6 _ s = simplexValue S 6 _ s + simplexValue S 6 _ s
  rw [cupInputBoundary_terms S 2 3, cupFirstBoundary_terms S 2 3, cupSecondBoundary_terms S 2 3]
  have h0 : cupTerm S A B s (awFront 2 3 ≫ SimplexCategory.δ (0 : Fin 7)) (awBack 2 3 ≫ SimplexCategory.δ (0 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 3) (awBack 3 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 2 3 ≫ SimplexCategory.δ (1 : Fin 7)) (awBack 2 3 ≫ SimplexCategory.δ (1 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 3) (awBack 3 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 2 3 ≫ SimplexCategory.δ (2 : Fin 7)) (awBack 2 3 ≫ SimplexCategory.δ (2 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 3) (awBack 3 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 2 3 ≫ SimplexCategory.δ (3 : Fin 7)) (awBack 2 3 ≫ SimplexCategory.δ (3 : Fin 7)) = cupTerm S A B s (awFront 2 4) (SimplexCategory.δ (1 : Fin 5) ≫ awBack 2 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 2 3 ≫ SimplexCategory.δ (4 : Fin 7)) (awBack 2 3 ≫ SimplexCategory.δ (4 : Fin 7)) = cupTerm S A B s (awFront 2 4) (SimplexCategory.δ (2 : Fin 5) ≫ awBack 2 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 2 3 ≫ SimplexCategory.δ (5 : Fin 7)) (awBack 2 3 ≫ SimplexCategory.δ (5 : Fin 7)) = cupTerm S A B s (awFront 2 4) (SimplexCategory.δ (3 : Fin 5) ≫ awBack 2 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 2 3 ≫ SimplexCategory.δ (6 : Fin 7)) (awBack 2 3 ≫ SimplexCategory.δ (6 : Fin 7)) = cupTerm S A B s (awFront 2 4) (SimplexCategory.δ (4 : Fin 5) ≫ awBack 2 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 3) (awBack 3 3) =
      cupTerm S A B s (awFront 2 4) (SimplexCategory.δ (0 : Fin 5) ≫ awBack 2 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,hextra]
  abel

theorem finiteCupLeibniz24 (S : SSet.{0}) (A : Cochain S 2) (B : Cochain S 4) :
    (S.chainComplex rationalCoeff).d 7 6 ≫ awCup S 2 4 A B =
      awCup S 3 4 ((S.chainComplex rationalCoeff).d 3 2 ≫ A) B +
      awCup S 2 5 A ((S.chainComplex rationalCoeff).d 5 4 ≫ B) := by
  apply cochain_ext_simplex S 7
  intro s
  change simplexValue S 7 _ s = simplexValue S 7 _ s + simplexValue S 7 _ s
  rw [cupInputBoundary_terms S 2 4, cupFirstBoundary_terms S 2 4, cupSecondBoundary_terms S 2 4]
  have h0 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (0 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (0 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 4) (awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (1 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (1 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 4) (awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (2 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (2 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 4) (awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (3 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (3 : Fin 8)) = cupTerm S A B s (awFront 2 5) (SimplexCategory.δ (1 : Fin 6) ≫ awBack 2 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (4 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (4 : Fin 8)) = cupTerm S A B s (awFront 2 5) (SimplexCategory.δ (2 : Fin 6) ≫ awBack 2 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (5 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (5 : Fin 8)) = cupTerm S A B s (awFront 2 5) (SimplexCategory.δ (3 : Fin 6) ≫ awBack 2 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (6 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (6 : Fin 8)) = cupTerm S A B s (awFront 2 5) (SimplexCategory.δ (4 : Fin 6) ≫ awBack 2 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h7 : cupTerm S A B s (awFront 2 4 ≫ SimplexCategory.δ (7 : Fin 8)) (awBack 2 4 ≫ SimplexCategory.δ (7 : Fin 8)) = cupTerm S A B s (awFront 2 5) (SimplexCategory.δ (5 : Fin 6) ≫ awBack 2 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 4) (awBack 3 4) =
      cupTerm S A B s (awFront 2 5) (SimplexCategory.δ (0 : Fin 6) ≫ awBack 2 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,hextra]
  abel

theorem finiteCupLeibniz30 (S : SSet.{0}) (A : Cochain S 3) (B : Cochain S 0) :
    (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 3 0 A B =
      awCup S 4 0 ((S.chainComplex rationalCoeff).d 4 3 ≫ A) B -
      awCup S 3 1 A ((S.chainComplex rationalCoeff).d 1 0 ≫ B) := by
  apply cochain_ext_simplex S 4
  intro s
  change simplexValue S 4 _ s = simplexValue S 4 _ s - simplexValue S 4 _ s
  rw [cupInputBoundary_terms S 3 0, cupFirstBoundary_terms S 3 0, cupSecondBoundary_terms S 3 0]
  have h0 : cupTerm S A B s (awFront 3 0 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 3 0 ≫ SimplexCategory.δ (0 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 5) ≫ awFront 4 0) (awBack 4 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 3 0 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 3 0 ≫ SimplexCategory.δ (1 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 5) ≫ awFront 4 0) (awBack 4 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 3 0 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 3 0 ≫ SimplexCategory.δ (2 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 5) ≫ awFront 4 0) (awBack 4 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 3 0 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 3 0 ≫ SimplexCategory.δ (3 : Fin 5)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 5) ≫ awFront 4 0) (awBack 4 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 3 0 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 3 0 ≫ SimplexCategory.δ (4 : Fin 5)) = cupTerm S A B s (awFront 3 1) (SimplexCategory.δ (1 : Fin 2) ≫ awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (4 : Fin 5) ≫ awFront 4 0) (awBack 4 0) =
      cupTerm S A B s (awFront 3 1) (SimplexCategory.δ (0 : Fin 2) ≫ awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,hextra]
  abel

theorem finiteCupLeibniz31 (S : SSet.{0}) (A : Cochain S 3) (B : Cochain S 1) :
    (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 3 1 A B =
      awCup S 4 1 ((S.chainComplex rationalCoeff).d 4 3 ≫ A) B -
      awCup S 3 2 A ((S.chainComplex rationalCoeff).d 2 1 ≫ B) := by
  apply cochain_ext_simplex S 5
  intro s
  change simplexValue S 5 _ s = simplexValue S 5 _ s - simplexValue S 5 _ s
  rw [cupInputBoundary_terms S 3 1, cupFirstBoundary_terms S 3 1, cupSecondBoundary_terms S 3 1]
  have h0 : cupTerm S A B s (awFront 3 1 ≫ SimplexCategory.δ (0 : Fin 6)) (awBack 3 1 ≫ SimplexCategory.δ (0 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 5) ≫ awFront 4 1) (awBack 4 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 3 1 ≫ SimplexCategory.δ (1 : Fin 6)) (awBack 3 1 ≫ SimplexCategory.δ (1 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 5) ≫ awFront 4 1) (awBack 4 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 3 1 ≫ SimplexCategory.δ (2 : Fin 6)) (awBack 3 1 ≫ SimplexCategory.δ (2 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 5) ≫ awFront 4 1) (awBack 4 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 3 1 ≫ SimplexCategory.δ (3 : Fin 6)) (awBack 3 1 ≫ SimplexCategory.δ (3 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 5) ≫ awFront 4 1) (awBack 4 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 3 1 ≫ SimplexCategory.δ (4 : Fin 6)) (awBack 3 1 ≫ SimplexCategory.δ (4 : Fin 6)) = cupTerm S A B s (awFront 3 2) (SimplexCategory.δ (1 : Fin 3) ≫ awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 3 1 ≫ SimplexCategory.δ (5 : Fin 6)) (awBack 3 1 ≫ SimplexCategory.δ (5 : Fin 6)) = cupTerm S A B s (awFront 3 2) (SimplexCategory.δ (2 : Fin 3) ≫ awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (4 : Fin 5) ≫ awFront 4 1) (awBack 4 1) =
      cupTerm S A B s (awFront 3 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,hextra]
  abel

theorem finiteCupLeibniz32 (S : SSet.{0}) (A : Cochain S 3) (B : Cochain S 2) :
    (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 3 2 A B =
      awCup S 4 2 ((S.chainComplex rationalCoeff).d 4 3 ≫ A) B -
      awCup S 3 3 A ((S.chainComplex rationalCoeff).d 3 2 ≫ B) := by
  apply cochain_ext_simplex S 6
  intro s
  change simplexValue S 6 _ s = simplexValue S 6 _ s - simplexValue S 6 _ s
  rw [cupInputBoundary_terms S 3 2, cupFirstBoundary_terms S 3 2, cupSecondBoundary_terms S 3 2]
  have h0 : cupTerm S A B s (awFront 3 2 ≫ SimplexCategory.δ (0 : Fin 7)) (awBack 3 2 ≫ SimplexCategory.δ (0 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 5) ≫ awFront 4 2) (awBack 4 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 3 2 ≫ SimplexCategory.δ (1 : Fin 7)) (awBack 3 2 ≫ SimplexCategory.δ (1 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 5) ≫ awFront 4 2) (awBack 4 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 3 2 ≫ SimplexCategory.δ (2 : Fin 7)) (awBack 3 2 ≫ SimplexCategory.δ (2 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 5) ≫ awFront 4 2) (awBack 4 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 3 2 ≫ SimplexCategory.δ (3 : Fin 7)) (awBack 3 2 ≫ SimplexCategory.δ (3 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 5) ≫ awFront 4 2) (awBack 4 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 3 2 ≫ SimplexCategory.δ (4 : Fin 7)) (awBack 3 2 ≫ SimplexCategory.δ (4 : Fin 7)) = cupTerm S A B s (awFront 3 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 3 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 3 2 ≫ SimplexCategory.δ (5 : Fin 7)) (awBack 3 2 ≫ SimplexCategory.δ (5 : Fin 7)) = cupTerm S A B s (awFront 3 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 3 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 3 2 ≫ SimplexCategory.δ (6 : Fin 7)) (awBack 3 2 ≫ SimplexCategory.δ (6 : Fin 7)) = cupTerm S A B s (awFront 3 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 3 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (4 : Fin 5) ≫ awFront 4 2) (awBack 4 2) =
      cupTerm S A B s (awFront 3 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 3 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,hextra]
  abel

theorem finiteCupLeibniz33 (S : SSet.{0}) (A : Cochain S 3) (B : Cochain S 3) :
    (S.chainComplex rationalCoeff).d 7 6 ≫ awCup S 3 3 A B =
      awCup S 4 3 ((S.chainComplex rationalCoeff).d 4 3 ≫ A) B -
      awCup S 3 4 A ((S.chainComplex rationalCoeff).d 4 3 ≫ B) := by
  apply cochain_ext_simplex S 7
  intro s
  change simplexValue S 7 _ s = simplexValue S 7 _ s - simplexValue S 7 _ s
  rw [cupInputBoundary_terms S 3 3, cupFirstBoundary_terms S 3 3, cupSecondBoundary_terms S 3 3]
  have h0 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (0 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (0 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 5) ≫ awFront 4 3) (awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (1 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (1 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 5) ≫ awFront 4 3) (awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (2 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (2 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 5) ≫ awFront 4 3) (awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (3 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (3 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 5) ≫ awFront 4 3) (awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (4 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (4 : Fin 8)) = cupTerm S A B s (awFront 3 4) (SimplexCategory.δ (1 : Fin 5) ≫ awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (5 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (5 : Fin 8)) = cupTerm S A B s (awFront 3 4) (SimplexCategory.δ (2 : Fin 5) ≫ awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (6 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (6 : Fin 8)) = cupTerm S A B s (awFront 3 4) (SimplexCategory.δ (3 : Fin 5) ≫ awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h7 : cupTerm S A B s (awFront 3 3 ≫ SimplexCategory.δ (7 : Fin 8)) (awBack 3 3 ≫ SimplexCategory.δ (7 : Fin 8)) = cupTerm S A B s (awFront 3 4) (SimplexCategory.δ (4 : Fin 5) ≫ awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (4 : Fin 5) ≫ awFront 4 3) (awBack 4 3) =
      cupTerm S A B s (awFront 3 4) (SimplexCategory.δ (0 : Fin 5) ≫ awBack 3 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,hextra]
  abel

theorem finiteCupLeibniz34 (S : SSet.{0}) (A : Cochain S 3) (B : Cochain S 4) :
    (S.chainComplex rationalCoeff).d 8 7 ≫ awCup S 3 4 A B =
      awCup S 4 4 ((S.chainComplex rationalCoeff).d 4 3 ≫ A) B -
      awCup S 3 5 A ((S.chainComplex rationalCoeff).d 5 4 ≫ B) := by
  apply cochain_ext_simplex S 8
  intro s
  change simplexValue S 8 _ s = simplexValue S 8 _ s - simplexValue S 8 _ s
  rw [cupInputBoundary_terms S 3 4, cupFirstBoundary_terms S 3 4, cupSecondBoundary_terms S 3 4]
  have h0 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (0 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (0 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 5) ≫ awFront 4 4) (awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (1 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (1 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 5) ≫ awFront 4 4) (awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (2 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (2 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 5) ≫ awFront 4 4) (awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (3 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (3 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 5) ≫ awFront 4 4) (awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (4 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (4 : Fin 9)) = cupTerm S A B s (awFront 3 5) (SimplexCategory.δ (1 : Fin 6) ≫ awBack 3 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (5 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (5 : Fin 9)) = cupTerm S A B s (awFront 3 5) (SimplexCategory.δ (2 : Fin 6) ≫ awBack 3 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (6 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (6 : Fin 9)) = cupTerm S A B s (awFront 3 5) (SimplexCategory.δ (3 : Fin 6) ≫ awBack 3 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h7 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (7 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (7 : Fin 9)) = cupTerm S A B s (awFront 3 5) (SimplexCategory.δ (4 : Fin 6) ≫ awBack 3 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h8 : cupTerm S A B s (awFront 3 4 ≫ SimplexCategory.δ (8 : Fin 9)) (awBack 3 4 ≫ SimplexCategory.δ (8 : Fin 9)) = cupTerm S A B s (awFront 3 5) (SimplexCategory.δ (5 : Fin 6) ≫ awBack 3 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (4 : Fin 5) ≫ awFront 4 4) (awBack 4 4) =
      cupTerm S A B s (awFront 3 5) (SimplexCategory.δ (0 : Fin 6) ≫ awBack 3 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,hextra]
  abel

theorem finiteCupLeibniz40 (S : SSet.{0}) (A : Cochain S 4) (B : Cochain S 0) :
    (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 4 0 A B =
      awCup S 5 0 ((S.chainComplex rationalCoeff).d 5 4 ≫ A) B +
      awCup S 4 1 A ((S.chainComplex rationalCoeff).d 1 0 ≫ B) := by
  apply cochain_ext_simplex S 5
  intro s
  change simplexValue S 5 _ s = simplexValue S 5 _ s + simplexValue S 5 _ s
  rw [cupInputBoundary_terms S 4 0, cupFirstBoundary_terms S 4 0, cupSecondBoundary_terms S 4 0]
  have h0 : cupTerm S A B s (awFront 4 0 ≫ SimplexCategory.δ (0 : Fin 6)) (awBack 4 0 ≫ SimplexCategory.δ (0 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 6) ≫ awFront 5 0) (awBack 5 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 4 0 ≫ SimplexCategory.δ (1 : Fin 6)) (awBack 4 0 ≫ SimplexCategory.δ (1 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 6) ≫ awFront 5 0) (awBack 5 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 4 0 ≫ SimplexCategory.δ (2 : Fin 6)) (awBack 4 0 ≫ SimplexCategory.δ (2 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 6) ≫ awFront 5 0) (awBack 5 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 4 0 ≫ SimplexCategory.δ (3 : Fin 6)) (awBack 4 0 ≫ SimplexCategory.δ (3 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 6) ≫ awFront 5 0) (awBack 5 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 4 0 ≫ SimplexCategory.δ (4 : Fin 6)) (awBack 4 0 ≫ SimplexCategory.δ (4 : Fin 6)) = cupTerm S A B s (SimplexCategory.δ (4 : Fin 6) ≫ awFront 5 0) (awBack 5 0) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 4 0 ≫ SimplexCategory.δ (5 : Fin 6)) (awBack 4 0 ≫ SimplexCategory.δ (5 : Fin 6)) = cupTerm S A B s (awFront 4 1) (SimplexCategory.δ (1 : Fin 2) ≫ awBack 4 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (5 : Fin 6) ≫ awFront 5 0) (awBack 5 0) =
      cupTerm S A B s (awFront 4 1) (SimplexCategory.δ (0 : Fin 2) ≫ awBack 4 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,hextra]
  abel

theorem finiteCupLeibniz41 (S : SSet.{0}) (A : Cochain S 4) (B : Cochain S 1) :
    (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 4 1 A B =
      awCup S 5 1 ((S.chainComplex rationalCoeff).d 5 4 ≫ A) B +
      awCup S 4 2 A ((S.chainComplex rationalCoeff).d 2 1 ≫ B) := by
  apply cochain_ext_simplex S 6
  intro s
  change simplexValue S 6 _ s = simplexValue S 6 _ s + simplexValue S 6 _ s
  rw [cupInputBoundary_terms S 4 1, cupFirstBoundary_terms S 4 1, cupSecondBoundary_terms S 4 1]
  have h0 : cupTerm S A B s (awFront 4 1 ≫ SimplexCategory.δ (0 : Fin 7)) (awBack 4 1 ≫ SimplexCategory.δ (0 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 6) ≫ awFront 5 1) (awBack 5 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 4 1 ≫ SimplexCategory.δ (1 : Fin 7)) (awBack 4 1 ≫ SimplexCategory.δ (1 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 6) ≫ awFront 5 1) (awBack 5 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 4 1 ≫ SimplexCategory.δ (2 : Fin 7)) (awBack 4 1 ≫ SimplexCategory.δ (2 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 6) ≫ awFront 5 1) (awBack 5 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 4 1 ≫ SimplexCategory.δ (3 : Fin 7)) (awBack 4 1 ≫ SimplexCategory.δ (3 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 6) ≫ awFront 5 1) (awBack 5 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 4 1 ≫ SimplexCategory.δ (4 : Fin 7)) (awBack 4 1 ≫ SimplexCategory.δ (4 : Fin 7)) = cupTerm S A B s (SimplexCategory.δ (4 : Fin 6) ≫ awFront 5 1) (awBack 5 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 4 1 ≫ SimplexCategory.δ (5 : Fin 7)) (awBack 4 1 ≫ SimplexCategory.δ (5 : Fin 7)) = cupTerm S A B s (awFront 4 2) (SimplexCategory.δ (1 : Fin 3) ≫ awBack 4 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 4 1 ≫ SimplexCategory.δ (6 : Fin 7)) (awBack 4 1 ≫ SimplexCategory.δ (6 : Fin 7)) = cupTerm S A B s (awFront 4 2) (SimplexCategory.δ (2 : Fin 3) ≫ awBack 4 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (5 : Fin 6) ≫ awFront 5 1) (awBack 5 1) =
      cupTerm S A B s (awFront 4 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 4 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,hextra]
  abel

theorem finiteCupLeibniz42 (S : SSet.{0}) (A : Cochain S 4) (B : Cochain S 2) :
    (S.chainComplex rationalCoeff).d 7 6 ≫ awCup S 4 2 A B =
      awCup S 5 2 ((S.chainComplex rationalCoeff).d 5 4 ≫ A) B +
      awCup S 4 3 A ((S.chainComplex rationalCoeff).d 3 2 ≫ B) := by
  apply cochain_ext_simplex S 7
  intro s
  change simplexValue S 7 _ s = simplexValue S 7 _ s + simplexValue S 7 _ s
  rw [cupInputBoundary_terms S 4 2, cupFirstBoundary_terms S 4 2, cupSecondBoundary_terms S 4 2]
  have h0 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (0 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (0 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 6) ≫ awFront 5 2) (awBack 5 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (1 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (1 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 6) ≫ awFront 5 2) (awBack 5 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (2 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (2 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 6) ≫ awFront 5 2) (awBack 5 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (3 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (3 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 6) ≫ awFront 5 2) (awBack 5 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (4 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (4 : Fin 8)) = cupTerm S A B s (SimplexCategory.δ (4 : Fin 6) ≫ awFront 5 2) (awBack 5 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (5 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (5 : Fin 8)) = cupTerm S A B s (awFront 4 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (6 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (6 : Fin 8)) = cupTerm S A B s (awFront 4 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h7 : cupTerm S A B s (awFront 4 2 ≫ SimplexCategory.δ (7 : Fin 8)) (awBack 4 2 ≫ SimplexCategory.δ (7 : Fin 8)) = cupTerm S A B s (awFront 4 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (5 : Fin 6) ≫ awFront 5 2) (awBack 5 2) =
      cupTerm S A B s (awFront 4 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 4 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,hextra]
  abel

theorem finiteCupLeibniz43 (S : SSet.{0}) (A : Cochain S 4) (B : Cochain S 3) :
    (S.chainComplex rationalCoeff).d 8 7 ≫ awCup S 4 3 A B =
      awCup S 5 3 ((S.chainComplex rationalCoeff).d 5 4 ≫ A) B +
      awCup S 4 4 A ((S.chainComplex rationalCoeff).d 4 3 ≫ B) := by
  apply cochain_ext_simplex S 8
  intro s
  change simplexValue S 8 _ s = simplexValue S 8 _ s + simplexValue S 8 _ s
  rw [cupInputBoundary_terms S 4 3, cupFirstBoundary_terms S 4 3, cupSecondBoundary_terms S 4 3]
  have h0 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (0 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (0 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 6) ≫ awFront 5 3) (awBack 5 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (1 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (1 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 6) ≫ awFront 5 3) (awBack 5 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (2 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (2 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 6) ≫ awFront 5 3) (awBack 5 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (3 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (3 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 6) ≫ awFront 5 3) (awBack 5 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (4 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (4 : Fin 9)) = cupTerm S A B s (SimplexCategory.δ (4 : Fin 6) ≫ awFront 5 3) (awBack 5 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (5 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (5 : Fin 9)) = cupTerm S A B s (awFront 4 4) (SimplexCategory.δ (1 : Fin 5) ≫ awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (6 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (6 : Fin 9)) = cupTerm S A B s (awFront 4 4) (SimplexCategory.δ (2 : Fin 5) ≫ awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h7 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (7 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (7 : Fin 9)) = cupTerm S A B s (awFront 4 4) (SimplexCategory.δ (3 : Fin 5) ≫ awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h8 : cupTerm S A B s (awFront 4 3 ≫ SimplexCategory.δ (8 : Fin 9)) (awBack 4 3 ≫ SimplexCategory.δ (8 : Fin 9)) = cupTerm S A B s (awFront 4 4) (SimplexCategory.δ (4 : Fin 5) ≫ awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (5 : Fin 6) ≫ awFront 5 3) (awBack 5 3) =
      cupTerm S A B s (awFront 4 4) (SimplexCategory.δ (0 : Fin 5) ≫ awBack 4 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,hextra]
  abel

theorem finiteCupLeibniz44 (S : SSet.{0}) (A : Cochain S 4) (B : Cochain S 4) :
    (S.chainComplex rationalCoeff).d 9 8 ≫ awCup S 4 4 A B =
      awCup S 5 4 ((S.chainComplex rationalCoeff).d 5 4 ≫ A) B +
      awCup S 4 5 A ((S.chainComplex rationalCoeff).d 5 4 ≫ B) := by
  apply cochain_ext_simplex S 9
  intro s
  change simplexValue S 9 _ s = simplexValue S 9 _ s + simplexValue S 9 _ s
  rw [cupInputBoundary_terms S 4 4, cupFirstBoundary_terms S 4 4, cupSecondBoundary_terms S 4 4]
  have h0 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (0 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (0 : Fin 10)) = cupTerm S A B s (SimplexCategory.δ (0 : Fin 6) ≫ awFront 5 4) (awBack 5 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (1 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (1 : Fin 10)) = cupTerm S A B s (SimplexCategory.δ (1 : Fin 6) ≫ awFront 5 4) (awBack 5 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (2 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (2 : Fin 10)) = cupTerm S A B s (SimplexCategory.δ (2 : Fin 6) ≫ awFront 5 4) (awBack 5 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (3 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (3 : Fin 10)) = cupTerm S A B s (SimplexCategory.δ (3 : Fin 6) ≫ awFront 5 4) (awBack 5 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (4 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (4 : Fin 10)) = cupTerm S A B s (SimplexCategory.δ (4 : Fin 6) ≫ awFront 5 4) (awBack 5 4) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (5 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (5 : Fin 10)) = cupTerm S A B s (awFront 4 5) (SimplexCategory.δ (1 : Fin 6) ≫ awBack 4 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (6 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (6 : Fin 10)) = cupTerm S A B s (awFront 4 5) (SimplexCategory.δ (2 : Fin 6) ≫ awBack 4 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h7 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (7 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (7 : Fin 10)) = cupTerm S A B s (awFront 4 5) (SimplexCategory.δ (3 : Fin 6) ≫ awBack 4 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h8 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (8 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (8 : Fin 10)) = cupTerm S A B s (awFront 4 5) (SimplexCategory.δ (4 : Fin 6) ≫ awBack 4 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h9 : cupTerm S A B s (awFront 4 4 ≫ SimplexCategory.δ (9 : Fin 10)) (awBack 4 4 ≫ SimplexCategory.δ (9 : Fin 10)) = cupTerm S A B s (awFront 4 5) (SimplexCategory.δ (5 : Fin 6) ≫ awBack 4 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have hextra : cupTerm S A B s (SimplexCategory.δ (5 : Fin 6) ≫ awFront 5 4) (awBack 5 4) =
      cupTerm S A B s (awFront 4 5) (SimplexCategory.δ (0 : Fin 6) ≫ awBack 4 5) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hextra]
  abel

theorem finiteCup_closed (S : SSet.{0}) (p q : Fin 5)
    (A : Cochain S p.val) (B : Cochain S q.val)
    (hA : (S.chainComplex rationalCoeff).d (p.val+1) p.val ≫ A = 0)
    (hB : (S.chainComplex rationalCoeff).d (q.val+1) q.val ≫ B = 0) :
    (S.chainComplex rationalCoeff).d (p.val+q.val+1) (p.val+q.val) ≫
      awCup S p.val q.val A B = 0 := by
  fin_cases p <;> fin_cases q
  · change Cochain S 0 at A
    change Cochain S 0 at B
    change (S.chainComplex rationalCoeff).d 1 0 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 1 0 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 1 0 ≫ awCup S 0 0 A B = 0
    rw [finiteCupLeibniz00, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 0 at A
    change Cochain S 1 at B
    change (S.chainComplex rationalCoeff).d 1 0 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 2 1 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 2 1 ≫ awCup S 0 1 A B = 0
    rw [finiteCupLeibniz01, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 0 at A
    change Cochain S 2 at B
    change (S.chainComplex rationalCoeff).d 1 0 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 3 2 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 3 2 ≫ awCup S 0 2 A B = 0
    rw [finiteCupLeibniz02, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 0 at A
    change Cochain S 3 at B
    change (S.chainComplex rationalCoeff).d 1 0 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 4 3 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 0 3 A B = 0
    rw [finiteCupLeibniz03, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 0 at A
    change Cochain S 4 at B
    change (S.chainComplex rationalCoeff).d 1 0 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 5 4 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 0 4 A B = 0
    rw [finiteCupLeibniz04, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 1 at A
    change Cochain S 0 at B
    change (S.chainComplex rationalCoeff).d 2 1 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 1 0 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 2 1 ≫ awCup S 1 0 A B = 0
    rw [finiteCupLeibniz10, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 1 at A
    change Cochain S 1 at B
    change (S.chainComplex rationalCoeff).d 2 1 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 2 1 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 3 2 ≫ awCup S 1 1 A B = 0
    rw [finiteCupLeibniz11, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 1 at A
    change Cochain S 2 at B
    change (S.chainComplex rationalCoeff).d 2 1 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 3 2 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 1 2 A B = 0
    rw [finiteCupLeibniz12, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 1 at A
    change Cochain S 3 at B
    change (S.chainComplex rationalCoeff).d 2 1 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 4 3 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 1 3 A B = 0
    rw [finiteCupLeibniz13, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 1 at A
    change Cochain S 4 at B
    change (S.chainComplex rationalCoeff).d 2 1 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 5 4 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 1 4 A B = 0
    rw [finiteCupLeibniz14, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 2 at A
    change Cochain S 0 at B
    change (S.chainComplex rationalCoeff).d 3 2 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 1 0 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 3 2 ≫ awCup S 2 0 A B = 0
    rw [finiteCupLeibniz20, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 2 at A
    change Cochain S 1 at B
    change (S.chainComplex rationalCoeff).d 3 2 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 2 1 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 2 1 A B = 0
    rw [finiteCupLeibniz21, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 2 at A
    change Cochain S 2 at B
    change (S.chainComplex rationalCoeff).d 3 2 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 3 2 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 2 2 A B = 0
    rw [finiteCupLeibniz22, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 2 at A
    change Cochain S 3 at B
    change (S.chainComplex rationalCoeff).d 3 2 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 4 3 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 2 3 A B = 0
    rw [finiteCupLeibniz23, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 2 at A
    change Cochain S 4 at B
    change (S.chainComplex rationalCoeff).d 3 2 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 5 4 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 7 6 ≫ awCup S 2 4 A B = 0
    rw [finiteCupLeibniz24, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 3 at A
    change Cochain S 0 at B
    change (S.chainComplex rationalCoeff).d 4 3 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 1 0 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 4 3 ≫ awCup S 3 0 A B = 0
    rw [finiteCupLeibniz30, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 3 at A
    change Cochain S 1 at B
    change (S.chainComplex rationalCoeff).d 4 3 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 2 1 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 3 1 A B = 0
    rw [finiteCupLeibniz31, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 3 at A
    change Cochain S 2 at B
    change (S.chainComplex rationalCoeff).d 4 3 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 3 2 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 3 2 A B = 0
    rw [finiteCupLeibniz32, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 3 at A
    change Cochain S 3 at B
    change (S.chainComplex rationalCoeff).d 4 3 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 4 3 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 7 6 ≫ awCup S 3 3 A B = 0
    rw [finiteCupLeibniz33, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 3 at A
    change Cochain S 4 at B
    change (S.chainComplex rationalCoeff).d 4 3 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 5 4 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 8 7 ≫ awCup S 3 4 A B = 0
    rw [finiteCupLeibniz34, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 4 at A
    change Cochain S 0 at B
    change (S.chainComplex rationalCoeff).d 5 4 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 1 0 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 5 4 ≫ awCup S 4 0 A B = 0
    rw [finiteCupLeibniz40, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 4 at A
    change Cochain S 1 at B
    change (S.chainComplex rationalCoeff).d 5 4 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 2 1 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 6 5 ≫ awCup S 4 1 A B = 0
    rw [finiteCupLeibniz41, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 4 at A
    change Cochain S 2 at B
    change (S.chainComplex rationalCoeff).d 5 4 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 3 2 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 7 6 ≫ awCup S 4 2 A B = 0
    rw [finiteCupLeibniz42, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 4 at A
    change Cochain S 3 at B
    change (S.chainComplex rationalCoeff).d 5 4 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 4 3 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 8 7 ≫ awCup S 4 3 A B = 0
    rw [finiteCupLeibniz43, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]
  · change Cochain S 4 at A
    change Cochain S 4 at B
    change (S.chainComplex rationalCoeff).d 5 4 ≫ A = 0 at hA
    change (S.chainComplex rationalCoeff).d 5 4 ≫ B = 0 at hB
    change (S.chainComplex rationalCoeff).d 9 8 ≫ awCup S 4 4 A B = 0
    rw [finiteCupLeibniz44, hA, hB]
    simp only [awCup_zero_left, awCup_zero_right, add_zero, sub_zero]

theorem finiteRelativeCup_closed (P : SSetPair.{0}) (p q : Fin 5)
    (A : RelativeCochain P p.val) (B : Cochain P.right q.val)
    (hA : (P.chainComplex rationalCoeff).d (p.val+1) p.val ≫ A = 0)
    (hB : (P.right.chainComplex rationalCoeff).d (q.val+1) q.val ≫ B = 0) :
    (P.chainComplex rationalCoeff).d (p.val+q.val+1) (p.val+q.val) ≫
      relativeAWCup P p.val q.val A B = 0 := by
  apply relativeForget_injective P (p.val+q.val+1)
  rw [relativeForget_boundary, relativeAWCup_forget]
  change _ = 0
  apply finiteCup_closed P.right p q _ B _ hB
  rw [← relativeForget_boundary, hA]
  rfl

theorem finiteFirstCup_closed (P : SSetPair.{0}) (p q : Fin 5)
    (A : RelativeCochain P p.val) (B : Cochain P.right q.val)
    (hA : (P.chainComplex rationalCoeff).d (p.val+1) p.val ≫ A = 0)
    (hB : (P.right.chainComplex rationalCoeff).d (q.val+1) q.val ≫ B = 0) :
    (P.chainComplex rationalCoeff).d (p.val+q.val+1) (p.val+q.val) ≫
      firstAWCup P p.val q.val A B = 0 := by
  apply finiteRelativeCup_closed P p q _ B _ hB
  rw [← conjugateRelative_boundary, hA, conjugateRelative_zero]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
