import DiracReflection
import AffineDensity

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open scoped Matrix Kronecker BigOperators

namespace Knot036.Chart

open Gaussian

def mixedCurvature (P Q : Fin 4 → Spin) (F : Fin 6 → Hue) : Band :=
  ∑ j, ∑ k, (P j * Q k) ⊗ₖ ((1 / 2 : ℝ) • (Matrix.of (skewSix F j k) : Hue))

private theorem sum_four_square {A : Type*} [AddCommMonoid A] (m : Fin 4 → Fin 4 → A) :
    (∑ j, ∑ k, m j k) =
      (∑ j, m j j) + ∑ p, (m (diracPairFirst p) (diracPairSecond p) +
        m (diracPairSecond p) (diracPairFirst p)) := by
  norm_num [Fin.sum_univ_succ, diracPairFirst, diracPairSecond] <;> abel

private theorem half_pair (B : Spin) (C : Hue) :
    B ⊗ₖ ((1 / 2 : ℝ) • C) + (-B) ⊗ₖ ((1 / 2 : ℝ) • (-C)) = B ⊗ₖ C := by
  apply Matrix.ext
  rintro ⟨s, i⟩ ⟨t, j⟩
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  ring

private theorem read_six (F : Fin 6 → Hue) (p : Fin 6) :
    (Matrix.of (skewSix F (diracPairFirst p) (diracPairSecond p)) : Hue) = F p :=
  Matrix.ext (skewSix_read F p)

private theorem read_six_swap (F : Fin 6 → Hue) (p : Fin 6) :
    (Matrix.of (skewSix F (diracPairSecond p) (diracPairFirst p)) : Hue) = -F p := by
  apply Matrix.ext
  intro i j
  change skewSix F (diracPairSecond p) (diracPairFirst p) i j = -F p i j
  rw [skewSix_skew F (diracPairSecond p) (diracPairFirst p), skewSix_read]

private theorem read_six_diag (F : Fin 6 → Hue) (k : Fin 4) :
    (Matrix.of (skewSix F k k) : Hue) = 0 := by
  apply Matrix.ext
  intro i j
  change skewSix F k k i j = 0
  linarith [skewSix_skew F k k i j]

theorem mixed_six (P Q : Fin 4 → Spin)
    (h : ∀ i j, i ≠ j → P i * Q j = -(P j * Q i)) (F : Fin 6 → Hue) :
    mixedCurvature P Q F = ∑ p, (P (diracPairFirst p) * Q (diracPairSecond p)) ⊗ₖ F p := by
  let m (j k : Fin 4) : Band :=
    (P j * Q k) ⊗ₖ ((1 / 2 : ℝ) • (Matrix.of (skewSix F j k) : Hue))
  have hDiag (j : Fin 4) : m j j = 0 := by
    dsimp only [m]
    rw [read_six_diag, smul_zero, Matrix.kronecker_zero]
  have hPair (p : Fin 6) :
      m (diracPairFirst p) (diracPairSecond p) + m (diracPairSecond p) (diracPairFirst p) =
        (P (diracPairFirst p) * Q (diracPairSecond p)) ⊗ₖ F p := by
    have hNe : diracPairSecond p ≠ diracPairFirst p := by
      fin_cases p <;> decide
    dsimp only [m]
    rw [read_six, read_six_swap, h _ _ hNe]
    exact half_pair _ _
  change (∑ j, ∑ k, m j k) = _
  rw [sum_four_square]
  simp only [hDiag, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun p _ => hPair p

private theorem negate_left_tensor (B : Spin) (C : Hue) :
    (-B) ⊗ₖ C = -(B ⊗ₖ C) := by
  apply Matrix.ext
  rintro ⟨s, i⟩ ⟨t, j⟩
  simp only [Matrix.kronecker_apply, Matrix.neg_apply, neg_mul]

private theorem source_skew (i j : Fin 4) (hij : i ≠ j) :
    -(asdFin i)ᵀ * asdFin j = -(-(asdFin j)ᵀ * asdFin i) := by
  have h := asd_source_clifford i j
  rw [if_neg hij] at h
  simp only [neg_mul, neg_neg]
  calc
    _ = -((asdFin i)ᵀ * asdFin j) + ((asdFin i)ᵀ * asdFin j + (asdFin j)ᵀ * asdFin i) := by
      rw [h, add_zero]
    _ = _ := by abel

private theorem target_skew (i j : Fin 4) (hij : i ≠ j) :
    asdFin i * (-(asdFin j)ᵀ) = -(asdFin j * (-(asdFin i)ᵀ)) := by
  have h := asd_target_clifford i j
  rw [if_neg hij] at h
  simp only [mul_neg, neg_neg]
  calc
    _ = -(asdFin i * (asdFin j)ᵀ) + (asdFin i * (asdFin j)ᵀ + asdFin j * (asdFin i)ᵀ) := by
      rw [h, add_zero]
    _ = _ := by abel

private theorem read_pair_blocks (F : Fin 6 → Hue) (p : Fin 6) :
    diracPairCurvature (firstBlock F) (lastBlock F) p = F p := by
  fin_cases p <;> rfl

theorem mixed_source (F : Fin 6 → Hue) :
    mixedCurvature (fun j => -(asdFin j)ᵀ) asdFin F =
      sourceSymbolCurvature (firstBlock F) (lastBlock F) := by
  rw [mixed_six _ _ source_skew F, sourceSymbolCurvature, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [neg_mul, asd_source_product, read_pair_blocks, negate_left_tensor]

theorem mixed_target (F : Fin 6 → Hue) :
    mixedCurvature asdFin (fun j => -(asdFin j)ᵀ) F =
      -(∑ p, (reflection *
        (diracSigma (diracPairFirst p) * (diracSigma (diracPairSecond p))ᵀ) *
          reflection) ⊗ₖ F p) := by
  rw [mixed_six _ _ target_skew F, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_neg, asd_target_product, negate_left_tensor]

#print axioms mixedCurvature
#print axioms mixed_six
#print axioms mixed_source
#print axioms mixed_target

end Knot036.Chart
