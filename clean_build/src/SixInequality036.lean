import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators InnerProductSpace

namespace Knot036.Tail

open KnotHolonomy.FullContracts20261013.ASDGeometry

private theorem six_norm_add_sq_le (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  calc
    _ ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

/-- Bound the squared norm of the six alternating coefficients by the
product of the squared norms of the two input rows. -/
theorem six_error (u : Fin 4 → ℝ) (v : Fin 4 → ℂ) (r : Fin 6 → ℂ)
    (h : ∀ k, r k = u (pairFirst k) • v (pairSecond k) -
      u (pairSecond k) • v (pairFirst k)) :
    (∑ k, ‖r k‖ ^ 2) ≤ 2 * (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
  let g (k : Fin 6) : ℝ :=
    (u (pairFirst k)) ^ 2 * ‖v (pairSecond k)‖ ^ 2 +
      (u (pairSecond k)) ^ 2 * ‖v (pairFirst k)‖ ^ 2
  have hpoint (k : Fin 6) : ‖r k‖ ^ 2 ≤ 2 * g k := by
    rw [h k, sub_eq_add_neg]
    simpa only [g, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      six_norm_add_sq_le (u (pairFirst k) • v (pairSecond k))
        (-(u (pairSecond k) • v (pairFirst k)))
  have hprod : (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2) =
      (∑ k, g k) + ∑ i, (u i) ^ 2 * ‖v i‖ ^ 2 := by
    norm_num [g, Fin.sum_univ_succ, pairFirst, pairSecond] <;> ring
  have hdiag : 0 ≤ ∑ i, (u i) ^ 2 * ‖v i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg (u i)) (sq_nonneg ‖v i‖))
  calc
    (∑ k, ‖r k‖ ^ 2) ≤ ∑ k, 2 * g k := Finset.sum_le_sum (fun k _ ↦ hpoint k)
    _ = 2 * (∑ k, g k) := by rw [Finset.mul_sum]
    _ ≤ 2 * (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
      rw [mul_assoc, hprod]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdiag) (by norm_num)

private theorem complementary_sq_sum (w : Fin 6 → ℂ) :
    (∑ k, ‖w (complementaryPair k)‖ ^ 2) = ∑ k, ‖w k‖ ^ 2 := by
  norm_num [Fin.sum_univ_succ, complementaryPair] <;> ring

/-- The pairwise sum determines the sum of the inner products and the
squared norms, so the error row controls this quantity. -/
theorem six_estimate (w r : Fin 6 → ℂ)
    (h : ∀ k, w k + w (complementaryPair k) = r k + r (complementaryPair k)) :
    (∑ k, inner ℝ (w k) (w (complementaryPair k))) + (∑ k, ‖w k‖ ^ 2) ≤
      2 * ∑ k, ‖r k‖ ^ 2 := by
  have hExpand : (∑ k, ‖w k + w (complementaryPair k)‖ ^ 2) =
      2 * ((∑ k, inner ℝ (w k) (w (complementaryPair k))) + (∑ k, ‖w k‖ ^ 2)) := by
    simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum,
      complementary_sq_sum] <;> ring
  have hEq : (∑ k, ‖w k + w (complementaryPair k)‖ ^ 2) =
      ∑ k, ‖r k + r (complementaryPair k)‖ ^ 2 :=
    Finset.sum_congr rfl (fun k _ ↦ by rw [h k])
  have hBound : (∑ k, ‖r k + r (complementaryPair k)‖ ^ 2) ≤
      4 * ∑ k, ‖r k‖ ^ 2 := by
    calc
      _ ≤ ∑ k, 2 * (‖r k‖ ^ 2 + ‖r (complementaryPair k)‖ ^ 2) :=
        Finset.sum_le_sum (fun k _ ↦ six_norm_add_sq_le (r k) (r (complementaryPair k)))
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, complementary_sq_sum] <;> ring
  rw [hExpand] at hEq
  linarith only [hEq, hBound]

#print axioms six_error
#print axioms six_estimate

end Knot036.Tail
