import GaussianDecay
import TaylorColumn

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

private theorem scaled_sum_decay (N d : ℕ) (p : ℕ → Poly) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ),
      |∑ m ∈ Finset.range (N + 1), scaled m (p m) h x / h ^ d| ≤
        A / h ^ (4 + d) * Real.exp (-(∑ i, (x i / h) ^ 2) / 8) := by
  classical
  choose C hC hPacket using fun m : ℕ => packet_decay (p m)
  refine ⟨∑ m ∈ Finset.range (N + 1), C m, Finset.sum_nonneg (fun m _ => hC m), ?_⟩
  intro h hh hh1 x
  let G := Real.exp (-(∑ i, (x i / h) ^ 2) / 8)
  have hDenom : 0 ≤ h ^ (4 + d) := pow_nonneg hh.le _
  have hTerm (m : ℕ) :
      |scaled m (p m) h x / h ^ d| ≤ C m / h ^ (4 + d) * G := by
    have hRead : scaled m (p m) h x / h ^ d =
        (h ^ m * packet (p m) (fun i => x i / h)) / h ^ (4 + d) := by
      simp only [scaled, pow_add, div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      _ = (h ^ m / h ^ (4 + d)) * |packet (p m) (fun i => x i / h)| := by
        rw [hRead, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hh.le m), abs_of_nonneg hDenom]
        ring
      _ ≤ (1 / h ^ (4 + d)) * (C m * G) :=
        mul_le_mul (div_le_div_of_nonneg_right (pow_le_one₀ hh.le hh1) hDenom)
          (hPacket m (fun i => x i / h)) (abs_nonneg _) (one_div_nonneg.mpr hDenom)
      _ = C m / h ^ (4 + d) * G := by ring
  change |∑ m ∈ Finset.range (N + 1), scaled m (p m) h x / h ^ d| ≤
    (∑ m ∈ Finset.range (N + 1), C m) / h ^ (4 + d) * G
  rw [Finset.sum_div, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _ => hTerm m))

theorem bundle_gaussian_bounds (N : ℕ) (p : ℕ → Poly) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ),
      |bundle N p h x| ≤ A / h ^ 4 * Real.exp (-(∑ i, (x i / h) ^ 2) / 8) ∧
      (∀ j, |«partial» j (bundle N p h) x| ≤
        A / h ^ 5 * Real.exp (-(∑ i, (x i / h) ^ 2) / 8)) ∧
      (∀ j k, |«partial» j («partial» k (bundle N p h)) x| ≤
        A / h ^ 6 * Real.exp (-(∑ i, (x i / h) ^ 2) / 8)) := by
  classical
  obtain ⟨A₀, hA₀, h₀⟩ := scaled_sum_decay N 0 p
  choose A₁ hA₁ h₁ using fun j : Fin 4 => scaled_sum_decay N 1 (fun m => grad j (p m))
  choose A₂ hA₂ h₂ using fun j k : Fin 4 =>
    scaled_sum_decay N 2 (fun m => grad j (grad k (p m)))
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
  refine ⟨A, add_nonneg (add_nonneg hA₀ hT₁) hT₂, fun h hh hh1 x => ?_⟩
  let G := Real.exp (-(∑ i, (x i / h) ^ 2) / 8)
  have hEnlarge (d : ℕ) {B : ℝ} (hB : B ≤ A) : B / h ^ d * G ≤ A / h ^ d * G :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hB (pow_nonneg hh.le _)) (Real.exp_nonneg _)
  refine ⟨?_, fun j => ?_, fun j k => ?_⟩
  · have h : |bundle N p h x| ≤ A₀ / h ^ 4 * G := by
      simpa only [bundle, Nat.add_zero, pow_zero, div_one] using h₀ h hh hh1 x
    exact h.trans (hEnlarge 4 h₀A)
  · rw [bundle_partial]
    simpa only [pow_one] using (h₁ j h hh hh1 x).trans (hEnlarge 5 (h₁A j))
  · rw [bundle_second]
    exact (h₂ j k h hh hh1 x).trans (hEnlarge 6 (h₂A j k))

private theorem gaussian_inverse_power_decay (d l : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ), r ≤ ‖x‖ →
      (1 / h ^ d) * Real.exp (-(∑ i, (x i / h) ^ 2) / 8) ≤
        C * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16) := by
  let n := l + d
  let a := r ^ 2 / 16
  let C := (n.factorial : ℝ) / a ^ n
  have ha : 0 < a := div_pos (pow_pos hr _) (by norm_num)
  have hFac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hC : 0 ≤ C := div_nonneg hFac.le (pow_nonneg ha.le _)
  refine ⟨C, hC, fun h hh hh1 x hx => ?_⟩
  let q := ∑ i, (x i / h) ^ 2
  let Q := ∑ i, x i ^ 2
  have hQ₀ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hNorm : ‖x‖ ≤ Real.sqrt Q := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg Q)).2
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg Q)
    rw [sq_abs, Real.sq_sqrt hQ₀]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hRadius : r ^ 2 ≤ Q :=
    (pow_le_pow_left₀ hr.le (hx.trans hNorm) 2).trans_eq (Real.sq_sqrt hQ₀)
  have hq : q = Q / h ^ 2 := by
    simp only [q, Q, div_pow, Finset.sum_div]
  have haQ : a / h ^ 2 ≤ q / 16 := by
    calc
      a / h ^ 2 = (r ^ 2 / h ^ 2) / 16 := by dsimp only [a]; ring
      _ ≤ (Q / h ^ 2) / 16 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hRadius (sq_nonneg h)) (by norm_num)
      _ = q / 16 := by rw [hq]
  have hBase : 0 < a / h ^ 2 := div_pos ha (pow_pos hh _)
  have hExpLow : (a / h ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (q / 16) :=
    (Real.pow_div_factorial_le_exp _ hBase.le n).trans (Real.exp_le_exp.mpr haQ)
  have hInv : Real.exp (-q / 16) ≤ ((a / h ^ 2) ^ n / (n.factorial : ℝ))⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ (div_pos (pow_pos hBase n) hFac) hExpLow
  have hInvEq : ((a / h ^ 2) ^ n / (n.factorial : ℝ))⁻¹ = C * h ^ (2 * n) := by
    rw [div_pow, inv_div, div_div_eq_mul_div, pow_mul]
    dsimp only [C]
    ring
  have hPow : h ^ (2 * n) ≤ h ^ n :=
    pow_le_pow_of_le_one hh.le hh1 (by omega)
  have hGain : Real.exp (-q / 16) ≤ C * h ^ n :=
    (hInv.trans_eq hInvEq).trans (mul_le_mul_of_nonneg_left hPow hC)
  have hExp : Real.exp (-q / 8) = Real.exp (-q / 16) * Real.exp (-q / 16) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (1 / h ^ d) * Real.exp (-q / 8) ≤ C * h ^ l * Real.exp (-q / 16)
  calc
    _ = (1 / h ^ d) * Real.exp (-q / 16) * Real.exp (-q / 16) := by rw [hExp, mul_assoc]
    _ ≤ (1 / h ^ d) * (C * h ^ n) * Real.exp (-q / 16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGain
        (one_div_nonneg.mpr (pow_nonneg hh.le _))) (Real.exp_nonneg _)
    _ = _ := by
      rw [show n = l + d from rfl, pow_add]
      field_simp [hh.ne'] <;> ring

theorem bundle_gaussian_away (N : ℕ) (p : ℕ → Poly) (r : ℝ) (hr : 0 < r) (l : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ), r ≤ ‖x‖ →
      |bundle N p h x| ≤ M * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16) ∧
      (∀ j, |«partial» j (bundle N p h) x| ≤
        M * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16)) ∧
      (∀ j k, |«partial» j («partial» k (bundle N p h)) x| ≤
        M * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16)) := by
  obtain ⟨A, hA, hDecay⟩ := bundle_gaussian_bounds N p
  obtain ⟨C, hC, hGain⟩ := gaussian_inverse_power_decay 6 l r hr
  refine ⟨A * C, mul_nonneg hA hC, fun h hh hh1 x hx => ?_⟩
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
  obtain ⟨h₀, h₁, h₂⟩ := hDecay h hh hh1 x
  exact ⟨h₀.trans (hBoth 4 (by decide)), fun j => (h₁ j).trans (hBoth 5 (by decide)),
    fun j k => (h₂ j k).trans (hBoth 6 (by decide))⟩

private theorem abs_sum_mul_bound {I : Type*} [Fintype I] (f c : I → ℝ) (G : ℝ)
    (hf : ∀ i, |f i| ≤ c i * G) : |∑ i, f i| ≤ (∑ i, c i) * G := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hf i))

theorem bundle_cutoff_sum_decay {I : Type*} [Fintype I]
    (N : ℕ) (p : ℕ → I → Poly) (r : ℝ) (hr : 0 < r) (l : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ)
      (c₀ : I → ℝ) (c₁ : I → Fin 4 → ℝ) (c₂ : I → Fin 4 → Fin 4 → ℝ),
      (∀ b, |c₀ b| ≤ B) → (∀ b j, |c₁ b j| ≤ B) → (∀ b j k, |c₂ b j k| ≤ B) →
      (‖x‖ < r → (∀ b, c₀ b = 0) ∧ (∀ b j, c₁ b j = 0) ∧ (∀ b j k, c₂ b j k = 0)) →
      let F := fun b => bundle N (fun m => p m b) h
      |∑ b, (c₀ b * F b x + (∑ j, c₁ b j * «partial» j (F b) x) +
        (∑ j, ∑ k, c₂ b j k * «partial» j («partial» k (F b)) x))| ≤
        M * h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16) := by
  classical
  choose A hA hDecay using fun b : I => bundle_gaussian_away N (fun m => p m b) r hr l
  let T (b : I) := B * A b
  let C (b : I) := T b + (∑ _ : Fin 4, T b) + (∑ _ : Fin 4, ∑ _ : Fin 4, T b)
  have hT (b : I) : 0 ≤ T b := mul_nonneg hB (hA b)
  have hC (b : I) : 0 ≤ C b := add_nonneg
    (add_nonneg (hT b) (Finset.sum_nonneg (fun _ _ => hT b)))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hT b)))
  have hM : 0 ≤ ∑ b, C b := Finset.sum_nonneg (fun b _ => hC b)
  refine ⟨∑ b, C b, hM, fun h hh hh1 x c₀ c₁ c₂ hb₀ hb₁ hb₂ hZero => ?_⟩
  dsimp only
  by_cases hx : ‖x‖ < r
  · obtain ⟨hz₀, hz₁, hz₂⟩ := hZero hx
    simp only [hz₀, hz₁, hz₂, zero_mul, Finset.sum_const_zero, add_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hM (pow_nonneg hh.le _)) (Real.exp_nonneg _)
  · let F (b : I) := bundle N (fun m => p m b) h
    let G := h ^ l * Real.exp (-(∑ i, (x i / h) ^ 2) / 16)
    have hTerm (b : I) (c u : ℝ) (hc : |c| ≤ B) (hu : |u| ≤ A b * G) :
        |c * u| ≤ T b * G := by
      rw [abs_mul]
      exact (mul_le_mul hc hu (abs_nonneg _) hB).trans_eq (mul_assoc _ _ _).symm
    have hPoint (b : I) :
        |c₀ b * F b x + (∑ j, c₁ b j * «partial» j (F b) x) +
          (∑ j, ∑ k, c₂ b j k * «partial» j («partial» k (F b)) x)| ≤ C b * G := by
      obtain ⟨h₀, h₁, h₂⟩ := hDecay b h hh hh1 x (le_of_not_gt hx)
      have H₀ : |c₀ b * F b x| ≤ T b * G :=
        hTerm b _ _ (hb₀ b) (by simpa only [mul_assoc] using h₀)
      have H₁ : |∑ j, c₁ b j * «partial» j (F b) x| ≤ (∑ _ : Fin 4, T b) * G :=
        abs_sum_mul_bound _ _ G (fun j =>
          hTerm b _ _ (hb₁ b j) (by simpa only [mul_assoc] using h₁ j))
      have H₂ : |∑ j, ∑ k, c₂ b j k * «partial» j («partial» k (F b)) x| ≤
          (∑ _ : Fin 4, ∑ _ : Fin 4, T b) * G :=
        abs_sum_mul_bound _ _ G (fun j => abs_sum_mul_bound _ _ G (fun k =>
          hTerm b _ _ (hb₂ b j k) (by simpa only [mul_assoc] using h₂ j k)))
      calc
        _ ≤ |c₀ b * F b x| + |∑ j, c₁ b j * «partial» j (F b) x| +
            |∑ j, ∑ k, c₂ b j k * «partial» j («partial» k (F b)) x| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ T b * G + (∑ _ : Fin 4, T b) * G + (∑ _ : Fin 4, ∑ _ : Fin 4, T b) * G :=
          add_le_add (add_le_add H₀ H₁) H₂
        _ = C b * G := by dsimp only [C]; ring
    calc
      _ ≤ (∑ b, C b) * G := abs_sum_mul_bound _ _ G hPoint
      _ = _ := by dsimp only [G]; ring

#print axioms bundle_gaussian_bounds
#print axioms bundle_gaussian_away
#print axioms bundle_cutoff_sum_decay

end Knot036.Gaussian
end
