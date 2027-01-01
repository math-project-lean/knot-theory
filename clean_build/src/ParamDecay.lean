import ParamPoly

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400

open Set Topology
open scoped BigOperators

namespace Knot036.Gaussian

open private gaussian_inverse_power_decay from CutPacket

variable {Y : Type*} [TopologicalSpace Y] {U : Set Y}

theorem ParamPoly.decay {p : Y → Poly} (hp : ParamPoly U p) (hc : IsCompact U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ U, ∀ x : Fin 4 → ℝ,
      |packet (p y) x| ≤ A * Real.exp (-(∑ i, x i ^ 2) / 8) := by
  induction hp with
  | const q =>
    obtain ⟨A, hA, hPacket⟩ := packet_decay q
    exact ⟨A, hA, fun _ _ x => hPacket x⟩
  | @add p q _ _ hp hq =>
    obtain ⟨A, hA, hPacket⟩ := hp
    obtain ⟨B, hB, hPacket'⟩ := hq
    refine ⟨A + B, add_nonneg hA hB, fun y hy x => ?_⟩
    have hAdd : packet (p y + q y) x = packet (p y) x + packet (q y) x := by
      simp only [packet, map_add, mul_add]
    rw [hAdd, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hPacket y hy x) (hPacket' y hy x))
  | @scale p _ a ha ih =>
    obtain ⟨A, hA, hPacket⟩ := ih
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ha
    let C := max B 0
    have hC : 0 ≤ C := le_max_right _ _
    refine ⟨C * A, mul_nonneg hC hA, fun y hy x => ?_⟩
    have hScale : packet (a y • p y) x = a y * packet (p y) x := by
      simp only [packet, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      ring
    have hCoeff : |a y| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (hB y hy).trans (le_max_left _ _)
    rw [hScale, abs_mul]
    exact (mul_le_mul hCoeff (hPacket y hy x) (abs_nonneg _) hC).trans_eq
      (mul_assoc _ _ _).symm

private theorem param_scaled_sum_decay (hc : IsCompact U) (N d : ℕ)
    (p : Y → ℕ → Poly) (hp : ∀ m, ParamPoly U (fun y => p y m)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ U, ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ),
      |∑ m ∈ Finset.range (N + 1), scaled m (p y m) h x / h ^ d| ≤
        A / h ^ (4 + d) * Real.exp (-(∑ i, (x i / h) ^ 2) / 8) := by
  classical
  choose C hC hPacket using fun m : ℕ => (hp m).decay hc
  refine ⟨∑ m ∈ Finset.range (N + 1), C m, Finset.sum_nonneg (fun m _ => hC m), ?_⟩
  intro y hy h hh hh1 x
  let G := Real.exp (-(∑ i, (x i / h) ^ 2) / 8)
  have hDenom : 0 ≤ h ^ (4 + d) := pow_nonneg hh.le _
  have hTerm (m : ℕ) :
      |scaled m (p y m) h x / h ^ d| ≤ C m / h ^ (4 + d) * G := by
    have hRead : scaled m (p y m) h x / h ^ d =
        (h ^ m * packet (p y m) (fun i => x i / h)) / h ^ (4 + d) := by
      simp only [scaled, pow_add, div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      _ = (h ^ m / h ^ (4 + d)) * |packet (p y m) (fun i => x i / h)| := by
        rw [hRead, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hh.le m), abs_of_nonneg hDenom]
        ring
      _ ≤ (1 / h ^ (4 + d)) * (C m * G) :=
        mul_le_mul (div_le_div_of_nonneg_right (pow_le_one₀ hh.le hh1) hDenom)
          (hPacket m y hy (fun i => x i / h)) (abs_nonneg _) (one_div_nonneg.mpr hDenom)
      _ = C m / h ^ (4 + d) * G := by ring
  change |∑ m ∈ Finset.range (N + 1), scaled m (p y m) h x / h ^ d| ≤
    (∑ m ∈ Finset.range (N + 1), C m) / h ^ (4 + d) * G
  rw [Finset.sum_div, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _ => hTerm m))

theorem param_bundle_bounds (U : Set Y) (hc : IsCompact U) (N : ℕ)
    (p : Y → ℕ → Poly) (hp : ∀ m, ParamPoly U (fun y => p y m)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ U, ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ),
      |bundle N (p y) h x| ≤ A / h ^ 4 * Real.exp (-(∑ i, (x i / h) ^ 2) / 8) ∧
      (∀ j, |«partial» j (bundle N (p y) h) x| ≤
        A / h ^ 5 * Real.exp (-(∑ i, (x i / h) ^ 2) / 8)) ∧
      (∀ j k, |«partial» j («partial» k (bundle N (p y) h)) x| ≤
        A / h ^ 6 * Real.exp (-(∑ i, (x i / h) ^ 2) / 8)) := by
  classical
  obtain ⟨A₀, hA₀, h₀⟩ := param_scaled_sum_decay hc N 0 p hp
  choose A₁ hA₁ h₁ using fun j : Fin 4 =>
    param_scaled_sum_decay hc N 1 (fun y m => grad j (p y m)) (fun m => (hp m).gradient j)
  choose A₂ hA₂ h₂ using fun j k : Fin 4 =>
    param_scaled_sum_decay hc N 2 (fun y m => grad j (grad k (p y m)))
      (fun m => ((hp m).gradient k).gradient j)
  let T₁ := ∑ j, A₁ j
  let T₂ := ∑ j, ∑ k, A₂ j k
  let A := A₀ + T₁ + T₂
  have hT₁ : 0 ≤ T₁ := Finset.sum_nonneg (fun j _ => hA₁ j)
  have hRow (j : Fin 4) : 0 ≤ ∑ k, A₂ j k := Finset.sum_nonneg (fun k _ => hA₂ j k)
  have hT₂ : 0 ≤ T₂ := Finset.sum_nonneg (fun j _ => hRow j)
  have h₀A : A₀ ≤ A := by dsimp only [A]; linarith only [hT₁, hT₂]
  have h₁A (j : Fin 4) : A₁ j ≤ A := by
    have hj : A₁ j ≤ T₁ := Finset.single_le_sum (fun k _ => hA₁ k) (Finset.mem_univ j)
    exact hj.trans (by dsimp only [A]; linarith only [hA₀, hT₂])
  have h₂A (j k : Fin 4) : A₂ j k ≤ A := by
    have hk : A₂ j k ≤ ∑ i, A₂ j i := Finset.single_le_sum (fun i _ => hA₂ j i) (Finset.mem_univ k)
    have hj : (∑ i, A₂ j i) ≤ T₂ := Finset.single_le_sum (fun i _ => hRow i) (Finset.mem_univ j)
    exact (hk.trans hj).trans (by dsimp only [A]; linarith only [hA₀, hT₁])
  refine ⟨A, add_nonneg (add_nonneg hA₀ hT₁) hT₂, fun y hy h hh hh1 x => ?_⟩
  let G := Real.exp (-(∑ i, (x i / h) ^ 2) / 8)
  have hEnlarge (d : ℕ) {B : ℝ} (hB : B ≤ A) : B / h ^ d * G ≤ A / h ^ d * G :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hB (pow_nonneg hh.le _)) (Real.exp_nonneg _)
  refine ⟨?_, fun j => ?_, fun j k => ?_⟩
  · have hBundle : |bundle N (p y) h x| ≤ A₀ / h ^ 4 * G := by
      simpa only [bundle, Nat.add_zero, pow_zero, div_one] using h₀ y hy h hh hh1 x
    exact hBundle.trans (hEnlarge 4 h₀A)
  · rw [bundle_partial]
    simpa only [pow_one] using (h₁ j y hy h hh hh1 x).trans (hEnlarge 5 (h₁A j))
  · rw [bundle_second]
    exact (h₂ j k y hy h hh hh1 x).trans (hEnlarge 6 (h₂A j k))

theorem param_bundle_away (U : Set Y) (hc : IsCompact U) (N : ℕ)
    (p : Y → ℕ → Poly) (hp : ∀ m, ParamPoly U (fun y => p y m))
    (r : ℝ) (hr : 0 < r) (l : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ), r ≤ ‖x‖ →
      |bundle N (p y) h x| ≤ M * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16) ∧
      (∀ j, |«partial» j (bundle N (p y) h) x| ≤
        M * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16)) ∧
      (∀ j k, |«partial» j («partial» k (bundle N (p y) h)) x| ≤
        M * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16)) := by
  obtain ⟨A, hA, hDecay⟩ := param_bundle_bounds U hc N p hp
  obtain ⟨C, hC, hGain⟩ := gaussian_inverse_power_decay 6 l r hr
  refine ⟨A * C, mul_nonneg hA hC, fun y hy h hh hh1 x hx => ?_⟩
  let G₈ := Real.exp (-(∑ i, (x i / h) ^ 2) / 8)
  let G₁₆ := Real.exp (-(∑ i, (x i / h) ^ 2) / 16)
  have hBoth (d : ℕ) (hd : d ≤ 6) : A / h ^ d * G₈ ≤ (A * C) * h ^ l * G₁₆ := by
    calc
      _ ≤ A / h ^ 6 * G₈ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hA (pow_pos hh _) (pow_le_pow_of_le_one hh.le hh1 hd))
        (Real.exp_nonneg _)
      _ = A * ((1 / h ^ 6) * G₈) := by ring
      _ ≤ A * (C * h ^ l * G₁₆) := mul_le_mul_of_nonneg_left (hGain h hh hh1 x hx) hA
      _ = _ := by ring
  obtain ⟨h₀, h₁, h₂⟩ := hDecay y hy h hh hh1 x
  exact ⟨h₀.trans (hBoth 4 (by decide)), fun j => (h₁ j).trans (hBoth 5 (by decide)),
    fun j k => (h₂ j k).trans (hBoth 6 (by decide))⟩

#print axioms ParamPoly.decay
#print axioms param_bundle_bounds
#print axioms param_bundle_away

end Knot036.Gaussian
end
