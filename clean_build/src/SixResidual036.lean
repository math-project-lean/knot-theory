import PairBound036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open scoped BigOperators RealInnerProductSpace
open KnotHolonomy.FullContracts20261013.ASDGeometry

theorem six_residual (x y d : Fin 6 → ℂ) (u : Fin 4 → ℝ) (v : Fin 4 → ℂ) (f : ℝ)
    (ha : ∀ k, (x - y) (complementaryPair k) = -(x - y) k) (hx : x = 0 ∨ f = 1)
    (hd : ∀ k, d k = f • y k + (u (pairFirst k) • v (pairSecond k) -
      u (pairSecond k) • v (pairFirst k))) :
    qSix (x - d) (x - d) ≤ 4 * (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
  let w := x - d
  let r (k : Fin 6) : ℂ :=
    u (pairFirst k) • v (pairSecond k) - u (pairSecond k) • v (pairFirst k)
  have hScale (k : Fin 6) : f • x k = x k := by
    rcases hx with hZero | hOne
    · simp [hZero]
    · simp [hOne]
  have hd' (k : Fin 6) : d k = f • y k + r k := hd k
  have hw (k : Fin 6) : w k = f • (x - y) k + (-r) k := by
    change x k - d k = f • (x k - y k) + -(r k)
    rw [hd' k, smul_sub, hScale k]
    abel
  have hCompare (k : Fin 6) :
      w k + w (complementaryPair k) = (-r) k + (-r) (complementaryPair k) := by
    rw [hw k, hw (complementaryPair k), ha k, smul_neg]
    abel
  have hEstimate : qSix w w + (∑ k, ‖w k‖ ^ 2) ≤ 2 * (∑ k, ‖r k‖ ^ 2) := by
    simpa only [qSix, Pi.neg_apply, norm_neg] using six_estimate w (-r) hCompare
  change qSix w w ≤ _
  calc
    qSix w w ≤ qSix w w + (∑ k, ‖w k‖ ^ 2) :=
      le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => sq_nonneg ‖w k‖))
    _ ≤ 2 * (∑ k, ‖r k‖ ^ 2) := hEstimate
    _ ≤ 2 * (2 * (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (six_error u v r (fun _ => rfl)) (by norm_num)
    _ = _ := by ring

theorem six_positive (y d : Fin 6 → ℂ) (u : Fin 4 → ℝ) (v : Fin 4 → ℂ) (f : ℝ)
    (hf : 0 ≤ f) (hy : ∀ k, y (complementaryPair k) = y k)
    (hd : ∀ k, d k = f • y k + (u (pairFirst k) • v (pairSecond k) -
      u (pairSecond k) • v (pairFirst k))) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ qSix d y + ε * (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2) +
      ε⁻¹ * (∑ k, ‖y k‖ ^ 2) := by
  let r (k : Fin 6) : ℂ :=
    u (pairFirst k) • v (pairSecond k) - u (pairSecond k) • v (pairFirst k)
  have hd' (k : Fin 6) : d k = f • y k + r k := hd k
  have hSplit : qSix d y = f * qSix y y + qSix r y := by
    simp only [qSix, hd', inner_add_left, real_inner_smul_left, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hSelf : 0 ≤ qSix y y := by
    rw [qSix_self y hy]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg ‖y k‖)
  have hError := qSix_error u v r (fun _ => rfl) y ε hε
  linarith only [hSplit, mul_nonneg hf hSelf, hError, neg_abs_le (qSix r y)]

#print axioms six_residual
#print axioms six_positive

end Knot036.Tail
end
