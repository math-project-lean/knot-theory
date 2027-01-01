import RotatedLimit
import TwinAlgebra

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1700000

private theorem dirac_source_word (p : Fin 6) :
    (diracSigma (diracPairFirst p))ᵀ * diracSigma (diracPairSecond p) = U p := by
  have h₁ : J₁ᵀ = -J₁ := selfDualJ_transpose 0
  have h₂ : J₂ᵀ = -J₂ := selfDualJ_transpose 1
  have h₃ : J₃ᵀ = -J₃ := selfDualJ_transpose 2
  fin_cases p <;> simp [diracPairFirst, diracPairSecond, diracSigma, U, h₁, h₂, h₃,
    neg_mul, J₂_mul_J₃, J₃_mul_J₁, J₁_mul_J₂]

private theorem dirac_target_word (p : Fin 6) :
    diracSigma (diracPairFirst p) * (diracSigma (diracPairSecond p))ᵀ = -V p := by
  have h₁ : J₁ᵀ = -J₁ := selfDualJ_transpose 0
  have h₂ : J₂ᵀ = -J₂ := selfDualJ_transpose 1
  have h₃ : J₃ᵀ = -J₃ := selfDualJ_transpose 2
  fin_cases p <;> simp [diracPairFirst, diracPairSecond, diracSigma, V, h₁, h₂, h₃,
    mul_neg, J₂_mul_J₃, J₃_mul_J₁, J₁_mul_J₂]

theorem secondary_matrix_product (p : Fin 6) :
    fibreMatrix (secondary (diracPairFirst p) * primary (diracPairSecond p)) =
      (-U p) ⊗ₖ (1 : Hue) := by
  simp only [fibreMatrix_mul, secondary_matrix, primary_matrix, ← Matrix.mul_kronecker_mul,
    one_mul, neg_mul, asd_source_product, dirac_source_word]

theorem primary_matrix_product (p : Fin 6) :
    fibreMatrix (primary (diracPairFirst p) * secondary (diracPairSecond p)) =
      (reflection * V p * reflection) ⊗ₖ (1 : Hue) := by
  simp only [fibreMatrix_mul, secondary_matrix, primary_matrix, ← Matrix.mul_kronecker_mul,
    one_mul, mul_neg, asd_target_product, dirac_target_word, neg_mul, neg_neg]

theorem reflection_commutes_T (p : Fin 6) : reflection * T p = T p * reflection := by
  ext i j
  rw [reflection, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [T, P, Gaussian.H, diracPairFirst, diracPairSecond]

private theorem sum_kron_left {ι : Type*} [Fintype ι] (M : ι → Spin) (N : Hue) :
    (∑ i, M i) ⊗ₖ N = ∑ i, M i ⊗ₖ N := by
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem neg_kron_left (M : Spin) (N : Hue) : (-M) ⊗ₖ N = -(M ⊗ₖ N) := by
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.kronecker_apply, Matrix.neg_apply, neg_mul]

theorem source_potential_matrix (E : Fin 6 → Band) (R : CurvatureArray) (F : Fin 6 → Hue)
    (hE : ∀ p, E p = (∑ q, R p q • P q) ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ F p) :
    (∑ p, fibreMatrix (secondary (diracPairFirst p) * primary (diracPairSecond p)) * E p) =
      (baseSource R ⊗ₖ (1 : Hue)) - ∑ p, U p ⊗ₖ F p := by
  simp only [secondary_matrix_product, hE, mul_add, ← Matrix.mul_kronecker_mul, mul_one,
    one_mul, neg_mul, neg_kron_left, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    baseSource, sub_eq_add_neg]
  rw [sum_kron_left]

private theorem reflect_kron (M : Spin) (N : Hue) :
    reflectAction (M ⊗ₖ N) = (reflection * M * reflection) ⊗ₖ N := by
  simp only [reflectAction, reflectBand, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

private theorem reflect_add (M N : Band) :
    reflectAction (M + N) = reflectAction M + reflectAction N := by
  simp only [reflectAction, mul_add, add_mul]

private theorem reflect_sum (M : Fin 6 → Band) :
    reflectAction (∑ p, M p) = ∑ p, reflectAction (M p) := by
  simp only [reflectAction, Finset.mul_sum, Finset.sum_mul]

private theorem reflect_mul (M N : Band) :
    reflectAction M * reflectAction N = reflectAction (M * N) := by
  have hSq : reflectBand * reflectBand = 1 := by
    rw [reflectBand, ← Matrix.mul_kronecker_mul, reflect_sq, one_mul,
      Matrix.one_kronecker_one]
  calc
    _ = (reflectBand * M) * (reflectBand * reflectBand) * N * reflectBand := by
      simp only [reflectAction, mul_assoc]
    _ = _ := by rw [hSq, mul_one, reflectAction, mul_assoc reflectBand M N]

theorem target_potential_matrix (E : Fin 6 → Band) (R : CurvatureArray) (F : Fin 6 → Hue)
    (hE : ∀ p, E p = (∑ q, R p q • T q) ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ F p) :
    (∑ p, fibreMatrix (primary (diracPairFirst p) * secondary (diracPairSecond p)) * E p) =
      reflectAction ((baseTarget R ⊗ₖ (1 : Hue)) + ∑ p, V p ⊗ₖ F p) := by
  let C (p : Fin 6) : Spin := ∑ q, R p q • T q
  have hConj (p : Fin 6) : reflection * C p * reflection = C p := by
    have hComm : reflection * C p = C p * reflection := by
      simp only [C, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        reflection_commutes_T]
    rw [hComm, mul_assoc, reflect_sq, mul_one]
  have hFixed (p : Fin 6) : reflectAction (E p) = E p := by
    have h := hE p
    change E p = C p ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ F p at h
    rw [h, reflect_add, reflect_kron, reflect_kron, hConj p, mul_one, reflect_sq]
  have hWord (p : Fin 6) :
      fibreMatrix (primary (diracPairFirst p) * secondary (diracPairSecond p)) =
        reflectAction (V p ⊗ₖ (1 : Hue)) := by
    rw [primary_matrix_product, reflect_kron]
  have hTerm (p : Fin 6) :
      fibreMatrix (primary (diracPairFirst p) * secondary (diracPairSecond p)) * E p =
        reflectAction ((V p * C p) ⊗ₖ (1 : Hue) + V p ⊗ₖ F p) := by
    calc
      _ = reflectAction (V p ⊗ₖ (1 : Hue)) * reflectAction (E p) :=
        congrArg₂ (· * ·) (hWord p) (hFixed p).symm
      _ = reflectAction ((V p ⊗ₖ (1 : Hue)) * E p) := reflect_mul _ _
      _ = _ := by
        have h := hE p
        change E p = C p ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ F p at h
        rw [h]
        simp only [mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  calc
    _ = ∑ p, reflectAction ((V p * C p) ⊗ₖ (1 : Hue) + V p ⊗ₖ F p) :=
      Finset.sum_congr rfl (fun p _ => hTerm p)
    _ = reflectAction (∑ p, ((V p * C p) ⊗ₖ (1 : Hue) + V p ⊗ₖ F p)) := (reflect_sum _).symm
    _ = _ := by rw [Finset.sum_add_distrib, ← sum_kron_left] <;> rfl

#print axioms secondary_matrix_product
#print axioms primary_matrix_product
#print axioms reflection_commutes_T
#print axioms source_potential_matrix
#print axioms target_potential_matrix

end Knot036.Chart
