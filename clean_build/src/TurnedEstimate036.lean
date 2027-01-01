import TurnedRow036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1750000

open scoped BigOperators

namespace Knot036.Chart

open Gaussian

theorem rowFull_bound (R : Plane → Frame4) (H : ZeroMatrix)
    (P : Plane → ℕ → KernelMatrix Row) (s z : Plane) (h e N : ℝ)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (he : ∀ j < 6, |e * rowEval R H P s j z| ≤ N) :
    |e * rowFull R H P s h z| ≤ 6 * N ∧
      |e * (rowFull R H P s h z - rowStart R H P s h z) / h ^ 2| ≤ 3 * N := by
  let a : ℕ → ℝ := fun j => rowEval R H P s j z
  have hTerm (j k : ℕ) (hj : j < 6) : |e * (h ^ k * a j)| ≤ N := by
    rw [mul_left_comm e (h ^ k), abs_mul, abs_of_nonneg (pow_nonneg hh.1.le k)]
    calc
      _ ≤ 1 * |e * a j| := mul_le_mul_of_nonneg_right (pow_le_one₀ hh.1.le hh.2) (abs_nonneg _)
      _ ≤ N := by simpa only [one_mul] using he j hj
  constructor
  · have hSum : e * rowFull R H P s h z = ∑ j ∈ Finset.range 6, e * (h ^ j * a j) := by
      rw [rowFull, Finset.mul_sum]
    rw [hSum]
    calc
      _ ≤ ∑ j ∈ Finset.range 6, |e * (h ^ j * a j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range 6, N := Finset.sum_le_sum
        (fun j hj => hTerm j j (Finset.mem_range.mp hj))
      _ = 6 * N := by simp [Finset.sum_const, nsmul_eq_mul]
  · have hTail : e * (rowFull R H P s h z - rowStart R H P s h z) / h ^ 2 =
        e * (h ^ 1 * a 3) + e * (h ^ 2 * a 4) + e * (h ^ 3 * a 5) := by
      simp only [rowFull, rowStart, a, Finset.sum_range_succ, Finset.sum_range_zero]
      field_simp [hh.1.ne'] <;> ring
    rw [hTail]
    calc
      _ ≤ |e * (h ^ 1 * a 3) + e * (h ^ 2 * a 4)| + |e * (h ^ 3 * a 5)| := abs_add_le _ _
      _ ≤ |e * (h ^ 1 * a 3)| + |e * (h ^ 2 * a 4)| + |e * (h ^ 3 * a 5)| :=
        add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ N + N + N := add_le_add (add_le_add (hTerm 3 1 (by decide)) (hTerm 4 2 (by decide)))
        (hTerm 5 3 (by decide))
      _ = 3 * N := by ring

theorem turned_estimate (R : Plane → Frame4) (C : FibreConn) (H : ZeroMatrix)
    (P : Plane → ℕ → KernelMatrix Row) (σ τ : Fin 4 → FlatOp) (s z : Plane)
    (α h e t g B L M N : ℝ) (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    (ht : ∃ p q, localTravel α (pullForm C (R z) z) σ τ p q (P z))
    (hf : |deckTrace H z - t - h * g| ≤ B * h ^ 2)
    (hg : |lineTrace H C s z - g| ≤ L * h) (hg₀ : |g| ≤ L)
    (hp : |e * firstScalar α C R P s z| ≤ M)
    (he : ∀ j < 6, |e * rowEval R H P s j z| ≤ N) :
    |e * (rowFull R H P s h z - (α + h * firstScalar α C R P s z) * t) / h ^ 2| ≤
      |e * α| * (B + L) + M * (B + L) + 4 * N := by
  obtain ⟨p, q, ht⟩ := ht
  let f₁ : ℝ → ℝ := fun _ => deckTrace H z
  let g₁ : ℝ → ℝ := fun r => if r = 0 then g else lineTrace H C s z
  let p₁ : ℝ → ℝ := fun _ => e * firstScalar α C R P s z
  let k₁ : ℝ → ℝ := fun _ => e * rowEval R H P s 2 z
  have hf₁ : |f₁ h - t - h * g₁ 0| ≤ B * h ^ 2 := by
    simpa only [f₁, g₁, if_pos rfl] using hf
  have hg₁ : |g₁ h - g₁ 0| ≤ L * h := by
    simpa only [g₁, if_neg hh.1.ne', if_pos rfl] using hg
  have hZero : |g₁ 0| ≤ L := by
    simpa only [g₁, if_pos rfl] using hg₀
  have hBase := scalarTravelBound f₁ g₁ p₁ k₁ (e * α) t h B L M N
    hh.1 hh.2 hf₁ hg₁ hZero hp (he 2 (by decide))
  let t₀ := (α + h * firstScalar α C R P s z) * t
  have hNumerator : e * (rowStart R H P s h z - t₀) =
      (e * α) * f₁ h + h * (p₁ h * f₁ h - (e * α) * g₁ h) + h ^ 2 * k₁ h -
        (e * α + h * p₁ h) * t := by
    rw [rowStart_eq ht H s h]
    simp only [t₀, f₁, g₁, p₁, k₁, if_neg hh.1.ne']
    ring
  have hStart : |e * (rowStart R H P s h z - t₀) / h ^ 2| ≤
      |e * α| * (B + L) + M * (B + L) + N := by
    rw [hNumerator]
    exact hBase
  have hTail := (rowFull_bound R H P s z h e N hh he).2
  have hSplit : e * (rowFull R H P s h z - t₀) / h ^ 2 =
      e * (rowStart R H P s h z - t₀) / h ^ 2 +
        e * (rowFull R H P s h z - rowStart R H P s h z) / h ^ 2 := by ring
  change |e * (rowFull R H P s h z - t₀) / h ^ 2| ≤ _
  rw [hSplit]
  calc
    _ ≤ |e * (rowStart R H P s h z - t₀) / h ^ 2| +
        |e * (rowFull R H P s h z - rowStart R H P s h z) / h ^ 2| := abs_add_le _ _
    _ ≤ (|e * α| * (B + L) + M * (B + L) + N) + 3 * N := add_le_add hStart hTail
    _ = _ := by ring

#print axioms rowFull_bound
#print axioms turned_estimate

end Knot036.Chart

end
