import GaussianLine

noncomputable section

open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Gaussian

private theorem coordinate_growth (i : Fin 4) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ,
      |x i| ≤ C * Real.exp (a * ∑ j, x j ^ 2) := by
  let C : ℝ := 1 + a⁻¹
  have hInv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hC₁ : 1 ≤ C := by
    change 1 ≤ 1 + a⁻¹
    linarith only [hInv]
  have hC : 0 ≤ C := zero_le_one.trans hC₁
  have hCa : C*a = a+1 := by
    dsimp [C]
    rw [add_mul, one_mul, inv_mul_cancel₀ ha.ne']
  refine ⟨C,hC,?_⟩
  intro x
  let q := ∑ j, x j ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
  have hi : (x i)^2 ≤ q :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hAbs : |x i| ≤ 1 + (x i)^2 := by
    nlinarith only [sq_nonneg (|x i| - (1/2 : ℝ)), sq_abs (x i)]
  calc
    |x i| ≤ 1 + q := hAbs.trans (add_le_add_right hi 1)
    _ ≤ C + (a+1)*q :=
      add_le_add hC₁ (by nlinarith only [mul_nonneg ha.le hq])
    _ = C*(a*q+1) := by rw [← hCa]; ring
    _ ≤ C*Real.exp (a*q) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hC

private theorem polynomial_growth (p : Poly) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ,
      |MvPolynomial.eval x p| ≤ C * Real.exp (a * ∑ j, x j ^ 2) := by
  refine MvPolynomial.induction_on (motive := fun p : Poly =>
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ,
      |MvPolynomial.eval x p| ≤ C * Real.exp (a * ∑ j, x j ^ 2)) p ?_ ?_ ?_
  · intro c a ha
    refine ⟨|c|, abs_nonneg _, ?_⟩
    intro x
    have hq : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
    have hE : 1 ≤ Real.exp (a * ∑ j, x j ^ 2) :=
      (le_add_of_nonneg_left (mul_nonneg ha.le hq)).trans (Real.add_one_le_exp _)
    rw [MvPolynomial.eval_C]
    exact (mul_one |c|).symm.le.trans (mul_le_mul_of_nonneg_left hE (abs_nonneg _))
  · intro p q hp hq a ha
    obtain ⟨A,hA,hpA⟩ := hp a ha
    obtain ⟨B,hB,hqB⟩ := hq a ha
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    intro x
    rw [map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hpA x) (hqB x))
  · intro p i hp a ha
    have ha₂ : 0 < a / 2 := by positivity
    obtain ⟨A,hA,hpA⟩ := hp (a/2) ha₂
    obtain ⟨B,hB,hiB⟩ := coordinate_growth i (a/2) ha₂
    refine ⟨A*B,mul_nonneg hA hB,?_⟩
    intro x
    let q := ∑ j, x j ^ 2
    rw [map_mul, MvPolynomial.eval_X, abs_mul]
    calc
      _ ≤ (A*Real.exp ((a/2)*q))*(B*Real.exp ((a/2)*q)) :=
        mul_le_mul (hpA x) (hiB x) (abs_nonneg _) (mul_nonneg hA (Real.exp_nonneg _))
      _ = A*B*Real.exp (a*q) := by
        rw [show a*q = (a/2)*q + (a/2)*q by ring, Real.exp_add]
        ring

theorem packet_decay (p : Poly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 4 → ℝ,
      |packet p x| ≤ C * Real.exp (-(∑ i, x i ^ 2) / 8) := by
  obtain ⟨C,hC,hEval⟩ := polynomial_growth p (1/8) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro x
  let q := ∑ i, x i ^ 2
  have hBell : 0 ≤ bell x := Real.exp_nonneg _
  calc
    |packet p x| = bell x * |MvPolynomial.eval x p| := by
      rw [packet, abs_mul, abs_of_nonneg hBell]
    _ ≤ bell x * (C*Real.exp ((1/8 : ℝ)*q)) :=
      mul_le_mul_of_nonneg_left (hEval x) hBell
    _ = C*Real.exp (-q/8) := by
      change Real.exp (-q/4) * (C*Real.exp ((1/8 : ℝ)*q)) = C*Real.exp (-q/8)
      rw [show -q/8 = -q/4 + (1/8 : ℝ)*q by ring, Real.exp_add]
      ring

#print axioms packet_decay

end Knot036.Gaussian
end
