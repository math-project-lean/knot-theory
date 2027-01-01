import KnotHolonomy.ContractRevision20261020.NativeCompactConnectionBounds

/-! Finite scalar triangle estimate used by the actual native derivative
bound. The subsequent geometric theorem supplies every entry and every
bound from the SAME actual input tensor and native next tensor. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

theorem nativeFiniteCovariantBound {p n r : ℕ}
    (B0 B1 Bc Bg N0 N1 : ℝ)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBc : 0 ≤ Bc) (hBg : 0 ≤ Bg)
    (hN0 : 0 ≤ N0) (hN1 : 0 ≤ N1)
    (derivative output : ℝ) (connection coefficient : Fin r → ℝ)
    (christoffel updatedCoefficient : Fin p → Fin n → ℝ)
    (hformula : derivative = output - (∑ input : Fin r, connection input * coefficient input) +
      ∑ slot : Fin p, ∑ j : Fin n, christoffel slot j * updatedCoefficient slot j)
    (houtput : |output| ≤ B1 * N1)
    (hconnection : ∀ input, |connection input| ≤ Bc)
    (hcoefficient : ∀ input, |coefficient input| ≤ B0 * N0)
    (hchristoffel : ∀ slot j, |christoffel slot j| ≤ Bg)
    (hupdated : ∀ slot j, |updatedCoefficient slot j| ≤ B0 * N0) :
    |derivative| ≤
      (B1 + (r : ℝ) * Bc * B0 + (p : ℝ) * (n : ℝ) * Bg * B0) * (N0 + N1) := by
  have hconnTerm (input : Fin r) : |connection input * coefficient input| ≤ Bc * B0 * N0 := by
    rw [abs_mul]
    calc
      _ ≤ Bc * (B0 * N0) := mul_le_mul (hconnection input) (hcoefficient input) (abs_nonneg _) hBc
      _ = _ := by ring
  have hconnSum : |∑ input : Fin r, connection input * coefficient input| ≤
      (r : ℝ) * Bc * B0 * N0 := by
    calc
      _ ≤ ∑ input : Fin r, |connection input * coefficient input| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _input : Fin r, Bc * B0 * N0 := Finset.sum_le_sum (fun input _ => hconnTerm input)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hchristTerm (slot : Fin p) (j : Fin n) :
      |christoffel slot j * updatedCoefficient slot j| ≤ Bg * B0 * N0 := by
    rw [abs_mul]
    calc
      _ ≤ Bg * (B0 * N0) := mul_le_mul (hchristoffel slot j) (hupdated slot j) (abs_nonneg _) hBg
      _ = _ := by ring
  have hchristSum : |∑ slot : Fin p, ∑ j : Fin n, christoffel slot j * updatedCoefficient slot j| ≤
      (p : ℝ) * (n : ℝ) * Bg * B0 * N0 := by
    calc
      _ ≤ ∑ slot : Fin p, |∑ j : Fin n, christoffel slot j * updatedCoefficient slot j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ slot : Fin p, ∑ j : Fin n, |christoffel slot j * updatedCoefficient slot j| :=
        Finset.sum_le_sum (fun slot _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _slot : Fin p, ∑ _j : Fin n, Bg * B0 * N0 :=
        Finset.sum_le_sum (fun slot _ => Finset.sum_le_sum (fun j _ => hchristTerm slot j))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hD0 : 0 ≤ (r : ℝ) * Bc * B0 := by positivity
  have hD1 : 0 ≤ (p : ℝ) * (n : ℝ) * Bg * B0 := by positivity
  rw [hformula]
  calc
    _ ≤ (|output| + |∑ input : Fin r, connection input * coefficient input|) +
        |∑ slot : Fin p, ∑ j : Fin n, christoffel slot j * updatedCoefficient slot j| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ B1 * N1 + (r : ℝ) * Bc * B0 * N0 + (p : ℝ) * (n : ℝ) * Bg * B0 * N0 :=
      add_le_add (add_le_add houtput hconnSum) hchristSum
    _ ≤ B1 * (N0 + N1) + ((r : ℝ) * Bc * B0) * (N0 + N1) +
        ((p : ℝ) * (n : ℝ) * Bg * B0) * (N0 + N1) :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN0) hB1)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN1) hD0))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN1) hD1)
    _ = _ := by ring

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
