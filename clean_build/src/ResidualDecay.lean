import FiniteCancellation
import GaussianDecay

noncomputable section

open Finset
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Gaussian

private theorem packet_smul_at (a : ℝ) (p : Poly) (z : Fin 4 → ℝ) :
    packet (a • p) z = a * packet p z := by
  simp only [packet, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  ring

private theorem packet_sum_at {J : Type*} (s : Finset J) (f : J → Poly) (z : Fin 4 → ℝ) :
    packet (∑ j ∈ s, f j) z = ∑ j ∈ s, packet (f j) z := by
  simp only [packet, map_sum, Finset.mul_sum]

private theorem packet_high_at {I : Type*} (N : ℕ) (L : Corrections I)
    (p : ℕ → I → Poly) (h : ℝ) (i : I) (z : Fin 4 → ℝ) :
    packet (high N L p h i) z =
      ∑ j ∈ range (N+1), ∑ r ∈ range N,
        if j+r < N then 0 else h^(j+r-N) * packet (L r (p j) i) z := by
  unfold high
  rw [Finset.sum_apply, packet_sum_at]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_apply, packet_sum_at]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs
  · change packet (0 : Poly) z = 0
    simp [packet]
  · exact packet_smul_at _ _ _

theorem high_decay {I : Type*} (N : ℕ) (L : Corrections I) (p : ℕ → I → Poly) (i : I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z,
      |packet (high N L p h i) z| ≤ M * Real.exp (-(∑ j, z j ^ 2) / 8) := by
  classical
  let M (j r : ℕ) : ℝ := Classical.choose (packet_decay (L r (p j) i))
  have hM (j r : ℕ) : 0 ≤ M j r ∧ ∀ z : Fin 4 → ℝ,
      |packet (L r (p j) i) z| ≤ M j r * Real.exp (-(∑ k, z k ^ 2) / 8) :=
    Classical.choose_spec (packet_decay (L r (p j) i))
  refine ⟨∑ j ∈ range (N+1), ∑ r ∈ range N, M j r,
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun r _ => (hM j r).1)), ?_⟩
  intro h hpos hle z
  let G := Real.exp (-(∑ k, z k ^ 2) / 8)
  let term (j r : ℕ) := if j+r < N then 0 else h^(j+r-N) * packet (L r (p j) i) z
  have hTerm (j r : ℕ) : |term j r| ≤ M j r * G := by
    by_cases hlow : j+r < N
    · simp only [term, if_pos hlow, abs_zero]
      exact mul_nonneg (hM j r).1 (Real.exp_nonneg _)
    · simp only [term, if_neg hlow, abs_mul, abs_of_nonneg (pow_nonneg hpos.le _)]
      calc
        _ ≤ 1 * |packet (L r (p j) i) z| :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hpos.le hle) (abs_nonneg _)
        _ ≤ M j r * G := by rw [one_mul]; exact (hM j r).2 z
  calc
    |packet (high N L p h i) z| = |∑ j ∈ range (N+1), ∑ r ∈ range N, term j r| :=
      congrArg abs (packet_high_at N L p h i z)
    _ ≤ ∑ j ∈ range (N+1), |∑ r ∈ range N, term j r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (N+1), ∑ r ∈ range N, M j r * G := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun r _ => hTerm j r))
    _ = (∑ j ∈ range (N+1), ∑ r ∈ range N, M j r) * G := by
      simp only [Finset.sum_mul]

theorem error_decay_five {I : Type*} {L : Corrections I} {a : I → ℝ}
    {p : ℕ → I → Poly} (hs : solved 5 L a p) (i : I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z,
      |packet (error 5 L p h i) z / (2*h^6)| ≤ M * Real.exp (-(∑ j, z j ^ 2) / 8) := by
  obtain ⟨M,hM,hBound⟩ := high_decay 5 L p i
  refine ⟨M/2, div_nonneg hM (by norm_num), ?_⟩
  intro h hpos hle z
  have he : error 5 L p h i = h^6 • high 5 L p h i :=
    congrFun (factorization hs h) i
  have hCancel : packet (error 5 L p h i) z / (2*h^6) =
      packet (high 5 L p h i) z / 2 := by
    rw [he, packet_smul_at, mul_comm (h^6)]
    exact mul_div_mul_right _ _ (pow_ne_zero 6 hpos.ne')
  calc
    |packet (error 5 L p h i) z / (2*h^6)| = |packet (high 5 L p h i) z| / 2 := by
      rw [hCancel, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (M * Real.exp (-(∑ j, z j ^ 2) / 8)) / 2 :=
      div_le_div_of_nonneg_right (hBound h hpos hle z) (by norm_num)
    _ = _ := by ring

#print axioms high_decay
#print axioms error_decay_five

end Knot036.Gaussian
end
