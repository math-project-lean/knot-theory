import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped _root_.Topology NNReal ENNReal BigOperators Classical
set_option maxHeartbeats 418000000
set_option maxRecDepth 84000
set_option synthInstance.maxHeartbeats 2950000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformTranslationsOfTheMixedIncrementsRecoverTheStrongLipschitzDifferenceOnEveryInnerBall

section Helpers

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private theorem shift_mem {a x v : E} {r R : ℝ} (hx : x ∈ Metric.ball a r)
    (hv : ‖v‖ ≤ R - r) : x + v ∈ Metric.ball a R := by
  rw [Metric.mem_ball] at hx ⊢
  have h := dist_triangle (x + v) x a
  rw [dist_eq_norm (x + v) x, add_sub_cancel_left] at h
  linarith

private theorem derivative_tail {a : E} {s R L η : ℝ} (hs : s < R) (hL : 0 < L)
    (hη : 0 < η) (f : ℕ → E → F)
    (hd : ∀ n, ∀ x ∈ Metric.ball a R, DifferentiableAt ℝ (f n) x)
    (hlip : ∀ n, ∀ z ∈ Metric.ball a R, ∀ x ∈ Metric.ball a R,
      ‖fderiv ℝ (f n) z - fderiv ℝ (f n) x‖ ≤ L * dist z x)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ x ∈ Metric.ball a R, ‖f n x - f m x‖ ≤ e) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ Metric.ball a s,
      ‖fderiv ℝ (f n) x - fderiv ℝ (f m) x‖ ≤ η := by
  let t := min (R - s) (η / 4 / L)
  have ht : 0 < t := lt_min (sub_pos.mpr hs) (by positivity)
  have hLt : L * t ≤ η / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  obtain ⟨N, hN⟩ := hc (η / 4 * t) (by positivity)
  refine ⟨N, fun n hn m hm x hx => ?_⟩
  have hball : Metric.closedBall x t ⊆ Metric.ball a R := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    have htx : t ≤ R - s := min_le_left _ _
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle z x a]
  have hxx := Metric.mem_closedBall_self (x := x) ht.le
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hη.le fun u hu => ?_
  let y := x + t • u
  have hy : y - x = t • u := add_sub_cancel_left _ _
  have hnorm : ‖y - x‖ = t := by rw [hy, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
  have hyy : y ∈ Metric.closedBall x t := by
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm]
  have rem (k : ℕ) : ‖f k y - f k x - fderiv ℝ (f k) x (y - x)‖ ≤ η / 4 * t := by
    have hbound : ∀ z ∈ Metric.closedBall x t,
        ‖fderiv ℝ (f k) z - fderiv ℝ (f k) x‖ ≤ η / 4 := by
      intro z hz
      exact (hlip k z (hball hz) x (hball hxx)).trans
        ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) hL.le).trans hLt)
    have h := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => hd k z (hball hz)) hbound hxx hyy
    rwa [hnorm] at h
  let A := fderiv ℝ (f n) x - fderiv ℝ (f m) x
  have hstep : ‖A (y - x)‖ ≤ η * t := by
    let b := fun k => f k y - f k x - fderiv ℝ (f k) x (y - x)
    have eq : A (y - x) = ((f n y - f m y) - (f n x - f m x)) - (b n - b m) := by
      simp only [A, b, sub_apply]
      abel
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    have hyx := (norm_sub_le (f n y - f m y) (f n x - f m x)).trans
      (add_le_add (hN n hn m hm y (hball hyy)) (hN n hn m hm x (hball hxx)))
    have hbb := (norm_sub_le (b n) (b m)).trans (add_le_add (rem n) (rem m))
    exact (add_le_add hyx hbb).trans (by linarith)
  rw [hy, map_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_comm t] at hstep
  exact (mul_le_mul_iff_left₀ ht).mp hstep

private theorem increment_deriv {g : E → F} {z : E} (h : DifferentiableAt ℝ g z) :
    HasFDerivAt (fun v => g (z + v) - g z) (fderiv ℝ g z) (0 : E) := by
  have h₁ : HasFDerivAt (fun v => z + v) (ContinuousLinearMap.id ℝ E) (0 : E) :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add z
  have h₂ : HasFDerivAt g (fderiv ℝ g z) (z + 0) := by
    rw [add_zero]
    exact h.hasFDerivAt
  exact (h₂.comp (0 : E) h₁).sub_const (g z)

private theorem nat_norm (n : ℕ) (b : F) : ‖n • b‖ = (n : ℝ) * ‖b‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]

omit [NormedSpace ℝ F] in
private theorem telescope (P : ℕ → F) (b : F) (c : ℝ) (n : ℕ)
    (h : ∀ i < n, ‖(P i - P (i + 1)) - b‖ ≤ c) :
    ‖P 0 - P n - n • b‖ ≤ (n : ℝ) * c := by
  induction n with
  | zero => simp
  | succ k ih =>
    have heq : P 0 - P (k + 1) - (k + 1) • b =
        (P 0 - P k - k • b) + ((P k - P (k + 1)) - b) := by
      rw [succ_nsmul]
      abel
    rw [heq, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self _)))

-- Starting the last step at a shift shorter than δ also controls its endpoint,
-- since the latter is the very same shift applied to y.
private theorem amplify {x y : E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (H : E → F) (hx : ‖H x‖ ≤ ε * δ / 4)
    (hy : ∀ v : E, ‖v‖ < δ → ‖H (y + v)‖ ≤ ε * δ / 4)
    (ht : ∀ v : E, ‖v‖ < δ →
      ‖(H (x + v) - H (y + v)) - (H x - H y)‖ ≤ ε / 2 * dist x y) :
    ‖H x - H y‖ ≤ ε * dist x y := by
  by_cases he : x = y
  · simp [he]
  have hd := dist_pos.mpr he
  obtain ⟨k, hk⟩ := exists_nat_gt (δ / dist x y)
  have ex : ∃ i : ℕ, δ ≤ (i : ℝ) * dist x y := ⟨k, ((div_lt_iff₀ hd).mp hk).le⟩
  let n := Nat.find ex
  have hn : δ ≤ (n : ℝ) * dist x y := Nat.find_spec ex
  have hn0 : 0 < (n : ℝ) := pos_of_mul_pos_left (hδ.trans_le hn) hd.le
  let v := fun i : ℕ => i • (y - x)
  have hv (i : ℕ) (hi : i < n) : ‖v i‖ < δ := by
    change ‖i • (y - x)‖ < δ
    rw [nat_norm, ← dist_eq_norm, dist_comm y x]
    exact lt_of_not_ge (Nat.find_min ex hi)
  let P := fun i => H (x + v i)
  have hp (i : ℕ) : P (i + 1) = H (y + v i) := by
    unfold P v
    rw [succ_nsmul]
    congr 1
    abel
  have h0 : P 0 = H x := by simp [P, v]
  have hlast : ‖P n‖ ≤ ε * δ / 4 := by
    have hpos : 0 < n := by exact_mod_cast hn0
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hi, hp]
    exact hy _ (hv i (by rw [hi]; exact Nat.lt_succ_self i))
  have htelescope := telescope P (H x - H y) (ε / 2 * dist x y) n (by
    intro i hi
    rw [hp]
    exact ht _ (hv i hi))
  have hend := (norm_sub_le (P 0) (P n)).trans
    (add_le_add (show ‖P 0‖ ≤ ε * δ / 4 by rwa [h0]) hlast)
  have haux := norm_sub_le (P 0 - P n) (P 0 - P n - n • (H x - H y))
  rw [sub_sub_cancel, nat_norm] at haux
  apply (mul_le_mul_iff_right₀ hn0).mp
  linarith only [haux, hend, htelescope, mul_le_mul_of_nonneg_left hn hε.le]

end Helpers

theorem uniformly_cauchy_values_and_uniform_translation_of_the_normalized_second_increments_give_cauchy_first_derivatives_in_lipschitz_norm :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (a : E) (r R : ℝ), 0 < r → r < R →
    let U := Metric.ball a r
    let K := Metric.ball a R
    ∀ f : ℕ → E → F,
    let D := fun n => fderiv ℝ (f n)
    let bounds := fun (W : Set E) (b : E → F) (d : E → E →L[ℝ] F) (L : ℝ) =>
      (∀ x ∈ W, ‖b x‖ ≤ L ∧ ‖d x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖d x - d y‖ ≤ L * dist x y
    let diff := fun (u : E → F) (x y h : E) =>
      (u (x + h) - u x) - (u (y + h) - u y)
    (∀ n, ∀ x ∈ K, DifferentiableAt ℝ (f n) x) →
    (∃ L : ℝ, 0 < L ∧ ∀ n, bounds K (f n) (D n) L) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ x ∈ K, ‖f n x - f m x‖ ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n, ∀ x ∈ U, ∀ y ∈ U, ∀ v : E, ‖v‖ < δ →
        ∀ᶠ h : E in 𝓝 0,
          ‖diff (f n) (x + v) (y + v) h - diff (f n) x y h‖ ≤ ε * dist x y * ‖h‖) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      bounds U (fun x => f n x - f m x) (fun x => D n x - D m x) ε := by
  intro E F _ _ _ _ a r R _ hr U K f D bounds diff hd hb hc ht ε hε
  obtain ⟨L, hL, hl⟩ := hb
  let s := (r + R) / 2
  have hrs : r < s := by unfold s; linarith
  have hsR : s < R := by unfold s; linarith
  obtain ⟨ρ, hρ, hrho⟩ := ht (ε / 4) (by positivity)
  let δ := min ρ (s - r)
  have hδ : 0 < δ := lt_min hρ (sub_pos.mpr hrs)
  let η := min ε (ε * δ / 4)
  have hη : 0 < η := lt_min hε (by positivity)
  have hU : U ⊆ Metric.ball a s := Metric.ball_subset_ball hrs.le
  have hK : Metric.ball a s ⊆ K := Metric.ball_subset_ball hsR.le
  have hshift (x : E) (hx : x ∈ U) (v : E) (hv : ‖v‖ < δ) :
      x + v ∈ Metric.ball a s :=
    shift_mem hx (hv.le.trans (min_le_right _ _))
  obtain ⟨N, hN⟩ := derivative_tail (a := a) hsR hL hη f hd (fun k => (hl k).2) hc
  obtain ⟨M, hM⟩ := hc ε hε
  refine ⟨max N M, fun n hn m hm => ?_⟩
  let H := fun z => D n z - D m z
  have hH : ∀ z ∈ Metric.ball a s, ‖H z‖ ≤ η :=
    hN n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
  constructor
  · intro x hx
    exact ⟨hM n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
      x (hK (hU hx)), (hH x (hU hx)).trans (min_le_left _ _)⟩
  intro x hx y hy
  refine amplify hδ hε H ((hH x (hU hx)).trans (min_le_right _ _))
    (fun v hv => (hH _ (hshift y hy v hv)).trans (min_le_right _ _)) ?_
  intro v hv
  let B := fun k => (D k (x + v) - D k (y + v)) - (D k x - D k y)
  have hB (k : ℕ) : ‖B k‖ ≤ ε / 4 * dist x y := by
    have hdif : HasFDerivAt
        (fun h => diff (f k) (x + v) (y + v) h - diff (f k) x y h) (B k) (0 : E) :=
      ((increment_deriv (hd k _ (hK (hshift x hx v hv)))).sub
        (increment_deriv (hd k _ (hK (hshift y hy v hv))))).sub
        ((increment_deriv (hd k _ (hK (hU hx)))).sub
          (increment_deriv (hd k _ (hK (hU hy)))))
    apply hdif.le_of_lip' (by positivity)
    filter_upwards [hrho k x hx y hy v (hv.trans_le (min_le_left _ _))] with h hh
    simpa only [diff, add_zero, sub_self, sub_zero] using hh
  have eq : (H (x + v) - H (y + v)) - (H x - H y) = B n - B m := by
    unfold H B
    abel
  rw [eq]
  exact ((norm_sub_le _ _).trans (add_le_add (hB n) (hB m))).trans (by linarith)

end KnotHolonomy.ProofExecution20261113.OriginalUniformTranslationsOfTheMixedIncrementsRecoverTheStrongLipschitzDifferenceOnEveryInnerBall
