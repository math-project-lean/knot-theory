import KnotHolonomy.ProofExecution20261113.ExactHilbertBasisBoundedDiagonalMultiplier
import KnotHolonomy.ProofExecution20261113.SamePositiveHeatMapsIntoExactSquareDomain
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameHeatEvolutionAndGraphUniqueness

universe u v

open Set Filter LinearMap Module Complex Submodule
open scoped Topology ENNReal InnerProductSpace NNReal BigOperators

private theorem pow_mul_exp_neg_le (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (m : ℕ) :
    x ^ m * Real.exp (-a * x) ≤ (m.factorial : ℝ) * (a⁻¹) ^ m := by
  have hax : 0 ≤ a * x := mul_nonneg ha.le hx
  have hfact : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h1 : (a * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (a * x) :=
    Real.pow_div_factorial_le_exp (a * x) hax m
  have h2 : (a * x) ^ m ≤ (m.factorial : ℝ) * Real.exp (a * x) :=
    ((div_le_iff₀ hfact).mp h1).trans_eq (mul_comm _ _)
  have h3 : a ^ m * x ^ m * Real.exp (-a * x) ≤ (m.factorial : ℝ) := by
    calc
      a ^ m * x ^ m * Real.exp (-a * x) = (a * x) ^ m * Real.exp (-(a * x)) := by
        rw [← mul_pow, neg_mul]
      _ ≤ ((m.factorial : ℝ) * Real.exp (a * x)) * Real.exp (-(a * x)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (m.factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc
    x ^ m * Real.exp (-a * x) = (a⁻¹) ^ m * (a ^ m * x ^ m * Real.exp (-a * x)) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
    _ ≤ (a⁻¹) ^ m * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (pow_nonneg (inv_nonneg.mpr ha.le) m)
    _ = (m.factorial : ℝ) * (a⁻¹) ^ m := mul_comm _ _

private theorem heat_pow_exp_difference_bound (n : ℕ) (t x h : ℝ)
    (ht : 0 < t) (hx : 0 ≤ x) (hh : h ≠ 0) (habs : |h| ≤ t / 2) :
    |(x ^ n * Real.exp (-(t + h) * x) - x ^ n * Real.exp (-t * x)) / h +
      x ^ (n + 1) * Real.exp (-t * x)| ≤
    (((n + 2).factorial : ℝ) * (2 / t) ^ (n + 2)) * |h| := by
  let g : ℝ → ℝ := fun s => x ^ n * Real.exp (-s * x)
  let g' : ℝ → ℝ := fun s => -(x ^ (n + 1) * Real.exp (-s * x))
  let g'' : ℝ → ℝ := fun s => x ^ (n + 2) * Real.exp (-s * x)
  let M : ℝ := ((n + 2).factorial : ℝ) * (2 / t) ^ (n + 2)
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (by norm_num) ht.le) _)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u * x)) (Real.exp (-s * x) * (-1 * x)) s :=
      (((hasDerivAt_id s).neg).mul_const x).exp
    have hmul := hexp.const_mul (x ^ n)
    convert hmul using 1
    simp only [g']
    ring
  have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (g'' s) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u * x)) (Real.exp (-s * x) * (-1 * x)) s :=
      (((hasDerivAt_id s).neg).mul_const x).exp
    have hmul := (hexp.const_mul (x ^ (n + 1))).neg
    convert hmul using 1
    simp only [g'']
    ring
  let S : Set ℝ := Set.Icc (t - |h|) (t + |h|)
  have hS_conv : Convex ℝ S := convex_Icc (t - |h|) (t + |h|)
  have htS : t ∈ S := ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩
  have hthS : t + h ∈ S := by
    have hle := abs_le.mp (le_refl |h|)
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  have hg''_bound : ∀ u ∈ S, ‖g'' u‖ ≤ M := by
    intro u hu
    have hu_half : t / 2 ≤ u := by linarith [hu.1, habs]
    have hg''_nn : 0 ≤ g'' u := mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hg''_nn]
    have hexp_le : Real.exp (-u * x) ≤ Real.exp (-(t / 2) * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpow := pow_mul_exp_neg_le (t / 2) x (half_pos ht) hx (n + 2)
    have hinv : (t / 2)⁻¹ = 2 / t := inv_div t 2
    rw [hinv] at hpow
    calc
      x ^ (n + 2) * Real.exp (-u * x) ≤ x ^ (n + 2) * Real.exp (-(t / 2) * x) :=
        mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hx _)
      _ ≤ M := hpow
  let r : ℝ → ℝ := fun s => g s - g' t * s
  have hr_deriv : ∀ u ∈ S, HasDerivWithinAt r (g' u - g' t) S u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ => g' t * s) (g' t) u := by
      simpa using (hasDerivAt_id u).const_mul (g' t)
    exact ((hg_deriv u).sub hlin).hasDerivWithinAt
  have hr_bound : ∀ u ∈ S, ‖g' u - g' t‖ ≤ M * |h| := by
    intro u hu
    have h1 : ‖g' u - g' t‖ ≤ M * ‖u - t‖ :=
      hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v _ => (hg'_deriv v).hasDerivWithinAt) hg''_bound htS hu
    have hu_dist : ‖u - t‖ ≤ |h| := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact h1.trans (mul_le_mul_of_nonneg_left hu_dist hM_nonneg)
  have hrem : ‖r (t + h) - r t‖ ≤ (M * |h|) * ‖(t + h) - t‖ :=
    hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hr_deriv hr_bound htS hthS
  have hrem_abs :
      |x ^ n * Real.exp (-(t + h) * x) - x ^ n * Real.exp (-t * x) +
        h * (x ^ (n + 1) * Real.exp (-t * x))| ≤ M * |h| * |h| := by
    have hr_eq :
        r (t + h) - r t =
          x ^ n * Real.exp (-(t + h) * x) - x ^ n * Real.exp (-t * x) +
            h * (x ^ (n + 1) * Real.exp (-t * x)) := by
      simp only [r, g, g']
      ring
    have hdiff : ‖(t + h) - t‖ = |h| := by
      rw [add_sub_cancel_left, Real.norm_eq_abs]
    rw [← hr_eq, ← Real.norm_eq_abs]
    simpa only [hdiff] using hrem
  have habs_pos : 0 < |h| := abs_pos.mpr hh
  calc
    |(x ^ n * Real.exp (-(t + h) * x) - x ^ n * Real.exp (-t * x)) / h +
        x ^ (n + 1) * Real.exp (-t * x)|
      = |(x ^ n * Real.exp (-(t + h) * x) - x ^ n * Real.exp (-t * x) +
          h * (x ^ (n + 1) * Real.exp (-t * x))) / h| := by
        congr 1
        field_simp [hh]
    _ = |x ^ n * Real.exp (-(t + h) * x) - x ^ n * Real.exp (-t * x) +
          h * (x ^ (n + 1) * Real.exp (-t * x))| / |h| := abs_div _ _
    _ ≤ (M * |h| * |h|) / |h| := div_le_div_of_nonneg_right hrem_abs habs_pos.le
    _ = M * |h| := mul_div_cancel_right₀ (M * |h|) habs_pos.ne'

private theorem exists_heat_power_op
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (n : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    ∃ A : H →L[ℂ] H,
      ‖A‖ ≤ (n.factorial : ℝ) * ((t : ℝ)⁻¹) ^ n ∧
      (∀ (x : H) (j : I), b.repr (A x) j =
        (((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j) ∧
      (∀ B : H →L[ℂ] H,
        (∀ (x : H) (j : I), b.repr (B x) j =
          (((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j) →
        B = A) := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let C : ℝ := (n.factorial : ℝ) * ((t : ℝ)⁻¹) ^ n
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr htR.le) n)
  let k : I → ℂ := fun j =>
    ((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)
  have hk : ∀ j : I, ‖k j‖ ≤ C := by
    intro j
    have hre :
        k j = ((((ev j) ^ 2) ^ n * Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℝ) : ℂ) := by
      simp only [k]
      push_cast
      rfl
    rw [hre, Complex.norm_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) n) (Real.exp_pos _).le)]
    exact pow_mul_exp_neg_le (t : ℝ) ((ev j) ^ 2) htR (sq_nonneg _) n
  obtain ⟨A, hNorm, hCoeff, _, _, hUniq⟩ :=
    ExactHilbertBasisBoundedDiagonalMultiplier.original_hilbert_exact_bounded_diagonal_multiplier
      H I b k C hC hk
  exact ⟨A, hNorm, hCoeff, hUniq⟩

private theorem hasDerivAt_heat_power_op
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (n : ℕ) (F : ℝ≥0 → H →L[ℂ] H) (t : ℝ) (ht : 0 < t) (G : H →L[ℂ] H)
    (hF : ∀ (s : ℝ≥0), 0 < s → ∀ (x : H) (j : I), b.repr (F s x) j =
      (((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(s : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j)
    (hG : ∀ (x : H) (j : I), b.repr (G x) j =
      (((ev j : ℂ) ^ 2) ^ (n + 1) * (Real.exp (-t * (ev j) ^ 2) : ℂ)) * b.repr x j) :
    HasDerivAt (fun s : ℝ => F s.toNNReal) (-G) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply tendsto_sub_nhds_zero_iff.mp
  let M : ℝ := ((n + 2).factorial : ℝ) * (2 / t) ^ (n + 2)
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (by norm_num) ht.le) _)
  have hBound : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ‖h⁻¹ • (F (t + h).toNNReal - F t.toNNReal) - (-G)‖ ≤ M * |h| := by
    have hball : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |h| < t / 2 := by
      have hmem : Metric.ball (0 : ℝ) (t / 2) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (half_pos ht)
      filter_upwards [nhdsWithin_le_nhds hmem] with h hh
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh
    filter_upwards [self_mem_nhdsWithin, hball] with h hh hlt
    have hne : h ≠ 0 := hh
    have habs : |h| ≤ t / 2 := hlt.le
    have hth_pos : 0 < t + h := by
      have hle := abs_le.mp habs
      linarith [hle.1]
    have hth_nn : 0 < (t + h).toNNReal := Real.toNNReal_pos.mpr hth_pos
    have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hth_coe : ((t + h).toNNReal : ℝ) = t + h := Real.coe_toNNReal (t + h) hth_pos.le
    have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    let D : H →L[ℂ] H := h⁻¹ • (F (t + h).toNNReal - F t.toNNReal) - (-G)
    let k : I → ℂ := fun j =>
      ((((((ev j) ^ 2) ^ n * Real.exp (-(t + h) * (ev j) ^ 2) -
          ((ev j) ^ 2) ^ n * Real.exp (-t * (ev j) ^ 2)) / h +
        ((ev j) ^ 2) ^ (n + 1) * Real.exp (-t * (ev j) ^ 2)) : ℝ) : ℂ)
    have hk : ∀ j : I, ‖k j‖ ≤ M * |h| := by
      intro j
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact heat_pow_exp_difference_bound n t ((ev j) ^ 2) h ht (sq_nonneg _) hne habs
    obtain ⟨A, hANorm, _, _, _, hAUniq⟩ :=
      ExactHilbertBasisBoundedDiagonalMultiplier.original_hilbert_exact_bounded_diagonal_multiplier
        H I b k (M * |h|) (mul_nonneg hM_nonneg (abs_nonneg h)) hk
    have hD_eq : D = A := by
      apply hAUniq D
      intro x j
      have hD_apply : D x = h⁻¹ • (F (t + h).toNNReal x - F t.toNNReal x) + G x := by
        simp only [D, sub_neg_eq_add, _root_.add_apply, _root_.smul_apply, _root_.sub_apply]
      rw [hD_apply, ← algebraMap_smul ℂ h⁻¹, map_add, map_smul, map_sub]
      simp only [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Complex.coe_algebraMap]
      rw [hF (t + h).toNNReal hth_nn x j, hF t.toNNReal ht_nn x j, hG x j, hth_coe, ht_coe]
      simp only [k]
      push_cast
      ring
    simpa only [D, hD_eq] using hANorm
  have hLim : Tendsto (fun h : ℝ => M * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun h : ℝ => M * |h|) 0 :=
      (continuous_const.mul continuous_abs).continuousAt
    have h0 : Tendsto (fun h : ℝ => M * |h|) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hcont.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hBound hLim

theorem original_positive_time_heat_exponential_uniform_difference_bound :
  ∀ (t x h : ℝ), 0 < t → 0 ≤ x → h ≠ 0 → |h| ≤ t / 2 →
    |(Real.exp (-(t + h) * x) - Real.exp (-t * x)) / h +
       x * Real.exp (-t * x)| ≤ (8 / t ^ 2) * |h| := by
  intro t x h ht hx hh habs
  have h0 := heat_pow_exp_difference_bound 0 t x h ht hx hh habs
  have hconst : (((0 + 2).factorial : ℝ) * (2 / t) ^ (0 + 2)) = 8 / t ^ 2 := by
    have hfact : (Nat.factorial (0 + 2) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfact, zero_add, div_pow]
    ring
  rw [hconst] at h0
  simpa only [pow_zero, one_mul, zero_add, pow_one] using h0

theorem original_same_positive_time_heat_operator_norm_derivative :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (T : ℝ≥0 → H →L[ℂ] H),
    (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (T t x) j =
      (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) →
    ∀ (t : ℝ), 0 < t → ∀ U : H →L[ℂ] H,
      (∀ (x : H) (j : I), b.repr (U x) j =
        ((ev j : ℂ) ^ 2 * (Real.exp (-t * (ev j) ^ 2) : ℂ)) * b.repr x j) →
      HasDerivAt (fun s : ℝ => T s.toNNReal) (-U) t := by
  intro H _ _ _ I b ev T hHeat t ht U hU
  exact hasDerivAt_heat_power_op H I b ev 0 T t ht U
    (fun s _ x j => by simpa only [pow_zero, one_mul] using hHeat s x j)
    (fun x j => by simpa only [zero_add, pow_one] using hU x j)

theorem original_same_heat_all_square_powers_and_time_derivatives :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (P : H →ₗ.[ℂ] H) (T : ℝ≥0 → H →L[ℂ] H),
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j) →
    (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (T t x) j =
      (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) →
    ∃ W : ℕ → ℝ≥0 → H →L[ℂ] H,
      W 0 = T ∧
      ∀ (n : ℕ) (t : ℝ≥0), 0 < t →
        ‖W n t‖ ≤ (n.factorial : ℝ) * ((t : ℝ)⁻¹) ^ n ∧
        (∀ (x : H) (j : I), b.repr (W n t x) j =
          (((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j) ∧
        (∀ x : H, (W n t x, W (n + 1) t x) ∈ P.graph) ∧
        HasDerivAt (fun s : ℝ => W n s.toNNReal) (-(W (n + 1) t)) (t : ℝ) := by
  intro H _ _ _ I b ev P T hGraph hHeat
  let W : ℕ → ℝ≥0 → H →L[ℂ] H
    | 0 => T
    | 1 => fun t =>
        if ht : 0 < t then
          (SamePositiveHeatMapsIntoExactSquareDomain.original_same_positive_time_heat_maps_into_actual_dirac_square_domain
            H I b ev P T hGraph hHeat t ht).choose
        else 0
    | n + 2 => fun t =>
        if ht : 0 < t then
          (exists_heat_power_op H I b ev (n + 2) t ht).choose
        else 0
  have hW1 : ∀ (t : ℝ≥0) (ht : 0 < t),
      W 1 t = (SamePositiveHeatMapsIntoExactSquareDomain.original_same_positive_time_heat_maps_into_actual_dirac_square_domain
        H I b ev P T hGraph hHeat t ht).choose := by
    intro t ht
    simp [W, ht]
  have hWn : ∀ (n : ℕ) (t : ℝ≥0) (ht : 0 < t),
      W (n + 2) t = (exists_heat_power_op H I b ev (n + 2) t ht).choose := by
    intro n t ht
    simp [W, ht]
  have hW_norm : ∀ (n : ℕ) (t : ℝ≥0), 0 < t → ‖W n t‖ ≤ (n.factorial : ℝ) * ((t : ℝ)⁻¹) ^ n := by
    intro n t ht
    match n with
    | 0 =>
      obtain ⟨A, hANorm, _, hAUniq⟩ := exists_heat_power_op H I b ev 0 t ht
      have hTeq : T t = A := hAUniq (T t) (fun x j => by simpa only [pow_zero, one_mul] using hHeat t x j)
      simpa only [W, hTeq] using hANorm
    | 1 =>
      have hU :=
        (SamePositiveHeatMapsIntoExactSquareDomain.original_same_positive_time_heat_maps_into_actual_dirac_square_domain
          H I b ev P T hGraph hHeat t ht).choose_spec.1
      rw [hW1 t ht]
      simpa only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] using hU
    | n + 2 =>
      rw [hWn n t ht]
      exact (exists_heat_power_op H I b ev (n + 2) t ht).choose_spec.1
  have hW_coeff : ∀ (n : ℕ) (t : ℝ≥0), 0 < t → ∀ (x : H) (j : I),
      b.repr (W n t x) j =
        (((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j := by
    intro n t ht x j
    match n with
    | 0 =>
      simpa only [W, pow_zero, one_mul] using hHeat t x j
    | 1 =>
      have hU :=
        (SamePositiveHeatMapsIntoExactSquareDomain.original_same_positive_time_heat_maps_into_actual_dirac_square_domain
          H I b ev P T hGraph hHeat t ht).choose_spec.2.2 x j
      rw [hW1 t ht]
      simpa only [pow_one] using hU
    | n + 2 =>
      rw [hWn n t ht]
      exact (exists_heat_power_op H I b ev (n + 2) t ht).choose_spec.2.1 x j
  refine ⟨W, rfl, ?_⟩
  intro n t ht
  refine ⟨hW_norm n t ht, hW_coeff n t ht, ?_, ?_⟩
  · intro x
    apply (hGraph (W n t x) (W (n + 1) t x)).mpr
    intro j
    rw [hW_coeff (n + 1) t ht x j, hW_coeff n t ht x j]
    ring
  · have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    exact hasDerivAt_heat_power_op H I b ev n (W n) (t : ℝ) htR (W (n + 1) t)
      (hW_coeff n) (hW_coeff (n + 1) t ht)

theorem original_same_heat_classical_graph_ivp_unique :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (P : H →ₗ.[ℂ] H) (T : ℝ≥0 → H →L[ℂ] H),
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j) →
    (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (T t x) j =
      (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) →
    ∀ (x : H) (f : ℝ → H),
      ContinuousOn f (Set.Ici (0 : ℝ)) →
      f 0 = x →
      (∀ t : ℝ, 0 < t → ∃ y : H, (f t,y) ∈ P.graph ∧ HasDerivAt f (-y) t) →
      ∀ t : ℝ, 0 ≤ t → f t = T t.toNNReal x := by
  intro H _ _ _ I b ev P T hGraph hHeat x f hf_cont hf0 hf_ode t ht
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [hHeat t.toNNReal x j, Real.coe_toNNReal t ht]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hf0]
  let lam : ℝ := (ev j) ^ 2
  let φ : H →L[ℝ] ℂ := (innerSL ℂ (b j)).restrictScalars ℝ
  have hφ : ∀ v : H, φ v = b.repr v j := by
    intro v
    change innerSL ℂ (b j) v = b.repr v j
    rw [innerSL_apply_apply, b.repr_apply_apply]
  let c : ℝ → ℂ := fun s => φ (f s)
  let g : ℝ → ℂ := fun s => Real.exp (s * lam) • c s
  have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g 0 (Set.Ioi (0 : ℝ)) s := by
    intro s hs
    obtain ⟨y, hy_graph, hf_deriv⟩ := hf_ode s hs
    have hc_deriv : HasDerivAt c (φ (-y)) s :=
      φ.hasFDerivAt.comp_hasDerivAt s hf_deriv
    have hexp_deriv : HasDerivAt (fun u : ℝ => Real.exp (u * lam)) (Real.exp (s * lam) * lam) s := by
      have hlin : HasDerivAt (fun u : ℝ => u * lam) lam s := by
        simpa using (hasDerivAt_id s).mul_const lam
      exact hlin.exp
    have hmul : HasDerivAt g
        (Real.exp (s * lam) • φ (-y) + (Real.exp (s * lam) * lam) • c s) s :=
      hexp_deriv.smul hc_deriv
    have hzero : Real.exp (s * lam) • φ (-y) + (Real.exp (s * lam) * lam) • c s = 0 := by
      have hyj : φ (-y) = -((lam : ℂ) * c s) := by
        rw [map_neg, hφ y, (hGraph (f s) y).mp hy_graph j, ← hφ (f s)]
        simp only [lam, c]
        push_cast
        rfl
      rw [hyj, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rw [hzero] at hmul
    exact hmul.hasDerivWithinAt
  have hg_const : ∀ s ∈ Set.Ioi (0 : ℝ), g s = g t := by
    intro s hs
    have hdist : ‖g s - g t‖ ≤ (0 : ℝ) * ‖s - t‖ :=
      (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_deriv (fun _ _ => by simp) ht_pos hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdist
    exact hdist
  have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
    have hexp_cont : ContinuousOn (fun s : ℝ => Real.exp (s * lam)) (Set.Ici (0 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
    have hc_cont : ContinuousOn c (Set.Ici (0 : ℝ)) :=
      φ.continuous.comp_continuousOn hf_cont
    exact hexp_cont.smul hc_cont
  have hlim_zero : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
    (hg_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hlim_t : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g t)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hg_const s hs).symm)
  have hgt : g t = g 0 := tendsto_nhds_unique hlim_t hlim_zero
  have hg0 : g 0 = b.repr x j := by
    simp only [g, c, zero_mul, Real.exp_zero, one_smul, hφ, hf0]
  have hgt_eq : (Real.exp (t * lam) : ℂ) * b.repr (f t) j = b.repr x j := by
    rw [hg0] at hgt
    simpa only [g, c, Complex.real_smul, hφ] using hgt
  calc
    b.repr (f t) j = (Real.exp (-t * lam) : ℂ) * ((Real.exp (t * lam) : ℂ) * b.repr (f t) j) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have hsum : -t * lam + t * lam = 0 := by ring
      rw [hsum, Real.exp_zero, Complex.ofReal_one, one_mul]
    _ = (Real.exp (-t * (ev j) ^ 2) : ℂ) * b.repr x j := by
      rw [hgt_eq]

end KnotHolonomy.ProofExecution20261113.SameHeatEvolutionAndGraphUniqueness
