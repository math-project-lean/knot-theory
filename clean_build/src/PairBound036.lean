import SixInequality036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open scoped BigOperators RealInnerProductSpace
open KnotHolonomy.FullContracts20261013.ASDGeometry

def qSix (x y : Fin 6 → ℂ) : ℝ :=
  ∑ k, inner ℝ (x k) (y (complementaryPair k))

private theorem complementary_involution (k : Fin 6) :
    complementaryPair (complementaryPair k) = k := by
  fin_cases k <;> rfl

private def complementary_equiv : Fin 6 ≃ Fin 6 :=
  ⟨complementaryPair, complementaryPair, complementary_involution, complementary_involution⟩

theorem qSix_comm (x y : Fin 6 → ℂ) : qSix x y = qSix y x := by
  unfold qSix
  apply Fintype.sum_equiv complementary_equiv
  intro k
  change inner ℝ (x k) (y (complementaryPair k)) =
    inner ℝ (y (complementaryPair k)) (x (complementaryPair (complementaryPair k)))
  rw [complementary_involution]
  exact real_inner_comm _ _

theorem qSix_sub (x y : Fin 6 → ℂ) :
    qSix (x - y) (x - y) = qSix x x - 2 * qSix y x + qSix y y := by
  have hComm := qSix_comm x y
  unfold qSix at hComm ⊢
  simp only [Pi.sub_apply, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  linarith only [hComm]

theorem qSix_self (x : Fin 6 → ℂ) (h : ∀ k, x (complementaryPair k) = x k) :
    qSix x x = ∑ k, ‖x k‖ ^ 2 := by
  simp only [qSix, h, real_inner_self_eq_norm_sq]

theorem qSix_anti (x : Fin 6 → ℂ) (h : ∀ k, x (complementaryPair k) = -x k) :
    qSix x x = -(∑ k, ‖x k‖ ^ 2) := by
  simp only [qSix, h, inner_neg_right, real_inner_self_eq_norm_sq, Finset.sum_neg_distrib]

private theorem weighted_young (ε a b : ℝ) (hε : 0 < ε) :
    a * b ≤ (ε / 2) * a ^ 2 + ε⁻¹ * b ^ 2 := by
  have hInv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  have hSquare := mul_nonneg hInv (sq_nonneg (ε * a - b))
  have hExpand : ε⁻¹ * (ε * a - b) ^ 2 = ε * a ^ 2 - 2 * a * b + ε⁻¹ * b ^ 2 := by
    calc
      _ = (ε⁻¹ * ε) * (ε * a ^ 2 - 2 * a * b) + ε⁻¹ * b ^ 2 := by ring
      _ = _ := by rw [inv_mul_cancel₀ hε.ne', one_mul]
  rw [hExpand] at hSquare
  nlinarith only [hSquare, mul_nonneg hInv (sq_nonneg b)]

theorem qSix_error (u : Fin 4 → ℝ) (v : Fin 4 → ℂ) (r : Fin 6 → ℂ)
    (h : ∀ k, r k = u (pairFirst k) • v (pairSecond k) -
      u (pairSecond k) • v (pairFirst k))
    (y : Fin 6 → ℂ) (ε : ℝ) (hε : 0 < ε) :
    |qSix r y| ≤ ε * (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2) + ε⁻¹ * (∑ k, ‖y k‖ ^ 2) := by
  have hYSum : (∑ k, ‖y (complementaryPair k)‖ ^ 2) = ∑ k, ‖y k‖ ^ 2 :=
    Fintype.sum_equiv complementary_equiv _ _ (fun _ => rfl)
  calc
    |qSix r y| ≤ ∑ k, |inner ℝ (r k) (y (complementaryPair k))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ‖r k‖ * ‖y (complementaryPair k)‖ :=
      Finset.sum_le_sum (fun k _ => abs_real_inner_le_norm (r k) (y (complementaryPair k)))
    _ ≤ ∑ k, ((ε / 2) * ‖r k‖ ^ 2 + ε⁻¹ * ‖y (complementaryPair k)‖ ^ 2) :=
      Finset.sum_le_sum (fun k _ => weighted_young ε _ _ hε)
    _ = (ε / 2) * (∑ k, ‖r k‖ ^ 2) + ε⁻¹ * (∑ k, ‖y k‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hYSum]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      calc
        _ ≤ (ε / 2) * (2 * (∑ i, (u i) ^ 2) * (∑ i, ‖v i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (six_error u v r h) (div_nonneg hε.le (by norm_num))
        _ = _ := by ring

#print axioms qSix
#print axioms qSix_comm
#print axioms qSix_sub
#print axioms qSix_self
#print axioms qSix_anti
#print axioms qSix_error

end Knot036.Tail
end
