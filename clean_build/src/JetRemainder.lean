import JetOperator
import ResidualDecay

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

theorem scaled_remainder (m d : ℕ) (q : Poly) (hd : 4 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ j, |x j| ^ d) →
        |R x * (scaled m q h x / h ^ (d - 4))| ≤
          C * Real.exp (-(∑ j, (x j / h) ^ 2) / 8) := by
  classical
  choose C hC using fun j : Fin 4 => packet_decay (q * MvPolynomial.X j ^ d)
  refine ⟨A * ∑ j, C j, mul_nonneg hA (Finset.sum_nonneg (fun j _ => (hC j).1)), ?_⟩
  intro h hh hle x R hR
  let z : Fin 4 → ℝ := fun j => x j / h
  let G := Real.exp (-(∑ j, z j ^ 2) / 8)
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hx (j : Fin 4) : x j = h * z j := by
    dsimp [z]
    field_simp [hh0] <;> ring
  have hweight : (∑ j, |x j| ^ d) = h ^ d * ∑ j, |z j| ^ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hx j, abs_mul, abs_of_nonneg hh.le, mul_pow]
  have hscaled : scaled m q h x / h ^ (d - 4) = (h ^ m / h ^ d) * packet q z := by
    have hpow : h ^ 4 * h ^ (d - 4) = h ^ d := by
      rw [← pow_add, show 4 + (d - 4) = d by omega]
    change (h ^ m / h ^ 4 * packet q z) / h ^ (d - 4) = _
    rw [← hpow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hmono (j : Fin 4) :
      |z j| ^ d * |packet q z| = |packet (q * MvPolynomial.X j ^ d) z| := by
    rw [mul_comm q (MvPolynomial.X j ^ d), packet_mul, map_pow, MvPolynomial.eval_X,
      abs_mul, abs_pow]
  have hratio : 0 ≤ h ^ m / h ^ d := div_nonneg (pow_nonneg hh.le _) (pow_nonneg hh.le _)
  change |R x * (scaled m q h x / h ^ (d - 4))| ≤ (A * ∑ j, C j) * G
  calc
    _ = |R x| * ((h ^ m / h ^ d) * |packet q z|) := by
      simp only [hscaled, abs_mul, abs_of_nonneg hratio]
    _ ≤ (A * (∑ j, |x j| ^ d)) * ((h ^ m / h ^ d) * |packet q z|) :=
      mul_le_mul_of_nonneg_right hR (mul_nonneg hratio (abs_nonneg _))
    _ = A * (h ^ m * ((∑ j, |z j| ^ d) * |packet q z|)) := by
      rw [hweight]
      field_simp [pow_ne_zero d hh0] <;> ring
    _ = A * (h ^ m * ∑ j, |packet (q * MvPolynomial.X j ^ d) z|) := by
      rw [Finset.sum_mul]
      exact congrArg (fun s => A * (h ^ m * s)) (Finset.sum_congr rfl (fun j _ => hmono j))
    _ ≤ A * (∑ j, C j * G) := by
      apply mul_le_mul_of_nonneg_left _ hA
      calc
        _ ≤ 1 * (∑ j, |packet (q * MvPolynomial.X j ^ d) z|) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le hle)
            (Finset.sum_nonneg (fun j _ => abs_nonneg _))
        _ ≤ _ := by
          rw [one_mul]
          exact Finset.sum_le_sum (fun j _ => (hC j).2 z)
    _ = _ := by
      rw [← Finset.sum_mul]
      ring

private theorem sum_remainder (N d : ℕ) (q : ℕ → Poly) (hd : 4 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ j, |x j| ^ d) →
        |R x * (∑ m ∈ Finset.range (N + 1), scaled m (q m) h x / h ^ (d - 4))| ≤
          C * Real.exp (-(∑ j, (x j / h) ^ 2) / 8) := by
  classical
  choose C hC using fun m : ℕ => scaled_remainder m d (q m) hd A hA
  refine ⟨∑ m ∈ Finset.range (N + 1), C m, Finset.sum_nonneg (fun m _ => (hC m).1), ?_⟩
  intro h hh hle x R hR
  let G := Real.exp (-(∑ j, (x j / h) ^ 2) / 8)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m ∈ Finset.range (N + 1), |R x * (scaled m (q m) h x / h ^ (d - 4))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (N + 1), C m * G :=
      Finset.sum_le_sum (fun m _ => (hC m).2 h hh hle x R hR)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem bundle_remainder {I : Type*} (p : ℕ → I → Poly) (i : I) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ j, |x j| ^ 4) →
        |R x * bundle 5 (fun m => p m i) h x| ≤
          C * Real.exp (-(∑ j, (x j / h) ^ 2) / 8) := by
  simpa only [bundle, Nat.sub_self, pow_zero, div_one] using
    sum_remainder 5 4 (fun m => p m i) (by decide) A hA

theorem bundle_partial_remainder {I : Type*} (p : ℕ → I → Poly) (i : I) (j : Fin 4)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ k, |x k| ^ 5) →
        |R x * «partial» j (bundle 5 (fun m => p m i) h) x| ≤
          C * Real.exp (-(∑ k, (x k / h) ^ 2) / 8) := by
  simpa only [bundle_partial, show (5 : ℕ) - 4 = 1 by decide, pow_one] using
    sum_remainder 5 5 (fun m => grad j (p m i)) (by decide) A hA

theorem bundle_second_remainder {I : Type*} (p : ℕ → I → Poly) (i : I) (j k : Fin 4)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ l, |x l| ^ 6) →
        |R x * «partial» j («partial» k (bundle 5 (fun m => p m i) h)) x| ≤
          C * Real.exp (-(∑ l, (x l / h) ^ 2) / 8) := by
  simpa only [bundle_second, show (6 : ℕ) - 4 = 2 by decide] using
    sum_remainder 5 6 (fun m => grad j (grad k (p m i))) (by decide) A hA

#print axioms scaled_remainder
#print axioms bundle_remainder
#print axioms bundle_partial_remainder
#print axioms bundle_second_remainder

end Knot036.Gaussian
end
