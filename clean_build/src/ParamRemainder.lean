import ParamPoly

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

open Set Topology
open scoped BigOperators

namespace Knot036.Gaussian

variable {Y : Type*} [TopologicalSpace Y] {K : Set Y}

private theorem param_scaled_remainder (hk : IsCompact K) (p : Y → Poly)
    (hp : ParamPoly K p) (m d : ℕ) (hd : 4 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ j, |x j| ^ d) →
        |R x * (scaled m (p y) h x / h ^ (d - 4))| ≤
          C * Real.exp (-(∑ j, (x j / h) ^ 2) / 8) := by
  induction hp with
  | const q =>
    obtain ⟨C, hC, hR⟩ := scaled_remainder m d q hd A hA
    exact ⟨C, hC, fun _ _ => hR⟩
  | @add p q _ _ ihp ihq =>
    obtain ⟨P, hP, hRp⟩ := ihp
    obtain ⟨Q, hQ, hRq⟩ := ihq
    refine ⟨P + Q, add_nonneg hP hQ, fun y hy h hh hle x R hR => ?_⟩
    have hAdd : scaled m (p y + q y) h x = scaled m (p y) h x + scaled m (q y) h x := by
      simp only [scaled, packet, map_add, mul_add]
    rw [hAdd, add_div, mul_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hRp y hy h hh hle x R hR) (hRq y hy h hh hle x R hR))
  | @scale p _ a ha ih =>
    obtain ⟨P, hP, hRp⟩ := ih
    obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn ha
    let M := max B 0
    have hM : 0 ≤ M := le_max_right _ _
    refine ⟨M * P, mul_nonneg hM hP, fun y hy h hh hle x R hR => ?_⟩
    have hCoeff : |a y| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (hB y hy).trans (le_max_left _ _)
    have hScale : scaled m (a y • p y) h x = a y * scaled m (p y) h x := by
      simp only [scaled, packet, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      ring
    have hMul : R x * (scaled m (a y • p y) h x / h ^ (d - 4)) =
        a y * (R x * (scaled m (p y) h x / h ^ (d - 4))) := by
      rw [hScale]
      ring
    rw [hMul, abs_mul]
    exact (mul_le_mul hCoeff (hRp y hy h hh hle x R hR) (abs_nonneg _) hM).trans_eq
      (mul_assoc _ _ _).symm

private theorem param_sum_remainder (hk : IsCompact K) (N d : ℕ) (p : Y → ℕ → Poly)
    (hp : ∀ m, ParamPoly K (fun y => p y m)) (hd : 4 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ j, |x j| ^ d) →
        |R x * (∑ m ∈ Finset.range (N + 1), scaled m (p y m) h x / h ^ (d - 4))| ≤
          C * Real.exp (-(∑ j, (x j / h) ^ 2) / 8) := by
  classical
  choose C hC using fun m : ℕ => param_scaled_remainder hk (fun y => p y m) (hp m) m d hd A hA
  refine ⟨∑ m ∈ Finset.range (N + 1), C m, Finset.sum_nonneg (fun m _ => (hC m).1), ?_⟩
  intro y hy h hh hle x R hR
  let G := Real.exp (-(∑ j, (x j / h) ^ 2) / 8)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m ∈ Finset.range (N + 1), |R x * (scaled m (p y m) h x / h ^ (d - 4))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (N + 1), C m * G :=
      Finset.sum_le_sum (fun m _ => (hC m).2 y hy h hh hle x R hR)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem param_remainder {I : Type*} [Fintype I] (K : Set Y) (hk : IsCompact K)
    (p : Y → ℕ → I → Poly) (hp : ∀ m i, ParamPoly K (fun y => p y m i))
    (i : I) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ j, |x j| ^ 4) →
        |R x * bundle 5 (fun m => p y m i) h x| ≤
          C * Real.exp (-(∑ j, (x j / h) ^ 2) / 8) := by
  simpa only [bundle, Nat.sub_self, pow_zero, div_one] using
    param_sum_remainder hk 5 4 (fun y m => p y m i) (fun m => hp m i) (by decide) A hA

theorem param_partial_remainder {I : Type*} [Fintype I] (K : Set Y) (hk : IsCompact K)
    (p : Y → ℕ → I → Poly) (hp : ∀ m i, ParamPoly K (fun y => p y m i))
    (i : I) (j : Fin 4) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ k, |x k| ^ 5) →
        |R x * «partial» j (bundle 5 (fun m => p y m i) h) x| ≤
          C * Real.exp (-(∑ k, (x k / h) ^ 2) / 8) := by
  simpa only [bundle_partial, show (5 : ℕ) - 4 = 1 by decide, pow_one] using
    param_sum_remainder hk 5 5 (fun y m => grad j (p y m i)) (fun m => (hp m i).gradient j)
      (by decide) A hA

theorem param_second_remainder {I : Type*} [Fintype I] (K : Set Y) (hk : IsCompact K)
    (p : Y → ℕ → I → Poly) (hp : ∀ m i, ParamPoly K (fun y => p y m i))
    (i : I) (j k : Fin 4) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (x : Fin 4 → ℝ) (R : (Fin 4 → ℝ) → ℝ),
        |R x| ≤ A * (∑ l, |x l| ^ 6) →
        |R x * «partial» j («partial» k (bundle 5 (fun m => p y m i) h)) x| ≤
          C * Real.exp (-(∑ l, (x l / h) ^ 2) / 8) := by
  simpa only [bundle_second, show (6 : ℕ) - 4 = 2 by decide] using
    param_sum_remainder hk 5 6 (fun y m => grad j (grad k (p y m i)))
      (fun m => ((hp m i).gradient k).gradient j) (by decide) A hA

#print axioms param_remainder
#print axioms param_partial_remainder
#print axioms param_second_remainder

end Knot036.Gaussian
end
