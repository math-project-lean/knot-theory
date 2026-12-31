import KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsActualInverseRoots
import KnotHolonomy.ProofExecution20261113.OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombPolarComparisonHasItsSameQuantitativeJets

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (AmbientMatrix)
open OriginalAmbientCoulombProjectionHasItsActualInverseRoots (actualInverseRoot)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (signTest actualSignProjection actualPolarTest actualPolarComparison)

def rootNormBound (ρ : ℝ) : ℝ := 1 + ρ / (2 * (1 - ρ))

def rootDifferenceBound (ρ : ℝ) : ℝ := 1 / (2 * (1 - ρ)^2)

def ExpectedActualMatrixPowersReadTheirOrderedDifference : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z W : AmbientMatrix I) (n : ℕ),
    Z ^ n - W ^ n = ∑ k ∈ Finset.range n, Z ^ k * (Z - W) * W ^ (n - 1 - k)

def ExpectedActualMatrixPowerDifferenceIsBoundedInTheSameNorm : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z W : AmbientMatrix I) (ρ : ℝ) (n : ℕ),
    0 ≤ ρ → ‖Z‖ ≤ ρ → ‖W‖ ≤ ρ →
    ‖Z ^ n - W ^ n‖ ≤ (n : ℝ) * ρ ^ (n - 1) * ‖Z - W‖

def ExpectedActualInverseRootIsLipschitzInItsSameBufferedSpectralBall : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z W : AmbientMatrix I) (ρ : ℝ),
    0 ≤ ρ → ρ < 1 → ‖Z‖ ≤ ρ → ‖W‖ ≤ ρ →
    ‖actualInverseRoot Z - actualInverseRoot W‖ ≤ rootDifferenceBound ρ * ‖Z - W‖

def ExpectedActualInverseRootHasItsUniformOperatorNormBound : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z : AmbientMatrix I) (ρ : ℝ),
    0 ≤ ρ → ρ < 1 → ‖Z‖ ≤ ρ →
    ‖actualInverseRoot Z‖ ≤ rootNormBound ρ

def ExpectedActualInverseRootDerivativeKeepsItsSameSpectralBound : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z : AmbientMatrix I) (ρ : ℝ),
    ‖Z‖ < ρ → ρ < 1 → ‖fderiv ℝ (actualInverseRoot (I := I)) Z‖ ≤ rootDifferenceBound ρ

def ExpectedActualPolarDenominatorsForTheSameSmoothProjectionStayClose : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P R Q : AmbientMatrix I),
    ‖P‖ ≤ 1 → ‖R‖ ≤ 1 →
    ‖actualPolarTest P Q - actualPolarTest R Q‖ ≤ (2 * ‖Q‖ + 1) * ‖P - R‖

def ExpectedActualPolarComparisonsForTheSameSmoothProjectionStayClose : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P R Q : AmbientMatrix I) (ρ : ℝ),
    ‖P‖ ≤ 1 → ‖R‖ ≤ 1 → 0 ≤ ρ → ρ < 1 →
    ‖actualPolarTest P Q‖ ≤ ρ → ‖actualPolarTest R Q‖ ≤ ρ →
    ‖actualPolarComparison P Q - actualPolarComparison R Q‖ ≤
      (‖Q‖ * (rootNormBound ρ + (2 * ‖Q‖ + 1) * rootDifferenceBound ρ)) * ‖P - R‖

def ExpectedActualSignProjectionRetainsTheSameQuantitativeStability : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (S T : AmbientMatrix I) (ρ M : ℝ),
    0 ≤ ρ → ρ < 1 → 0 ≤ M →
    ‖(2 : ℝ) • S - 1‖ ≤ M → ‖(2 : ℝ) • T - 1‖ ≤ M →
    ‖signTest S‖ ≤ ρ → ‖signTest T‖ ≤ ρ →
    ‖actualSignProjection S - actualSignProjection T‖ ≤
      (rootNormBound ρ + 2 * M^2 * rootDifferenceBound ρ) * ‖S - T‖

def ExpectedActualPolarComparisonIsJointlySmoothOnItsOwnOpenDomain : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I],
    let U := {pq : AmbientMatrix I × AmbientMatrix I | ‖actualPolarTest pq.1 pq.2‖ < 1}
    IsOpen U ∧ ContDiffOn ℝ ∞ (fun pq => actualPolarComparison pq.1 pq.2) U

def ExpectedActualPolarComparisonHasItsOrderedFirstPhysicalDerivative : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I]
    (P Q : E4 → AmbientMatrix I) (x : E4) (DP DQ : E4 →L[ℝ] AmbientMatrix I),
    let Z := actualPolarTest (P x) (Q x)
    let C := actualInverseRoot Z
    HasFDerivAt P DP x → HasFDerivAt Q DQ x → ‖Z‖ < 1 →
    ∀ v : E4,
      fderiv ℝ (fun y => actualPolarComparison (P y) (Q y)) x v =
        (DQ v * P x + Q x * DP v) * C + (Q x * P x) *
          fderiv ℝ (actualInverseRoot (I := I)) Z
            (DP v * Q x * P x + P x * DQ v * P x + P x * Q x * DP v - DP v)

def ExpectedActualVaryingOriginalProjectionsConvergeWithOneFixedSmoothComparison : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I]
    (K : Set E4) (P : ℕ → E4 → AmbientMatrix I) (R Q : E4 → AmbientMatrix I) (ρ M : ℝ),
    0 ≤ ρ → ρ < 1 → 0 ≤ M → (∀ x ∈ K, ‖Q x‖ ≤ M ∧ ‖R x‖ ≤ 1 ∧ ‖actualPolarTest (R x) (Q x)‖ ≤ ρ) →
    (∀ n x, x ∈ K → ‖P n x‖ ≤ 1 ∧ ‖actualPolarTest (P n x) (Q x)‖ ≤ ρ) →
    TendstoUniformlyOn P R atTop K →
    TendstoUniformlyOn (fun n x => actualPolarComparison (P n x) (Q x))
      (fun x => actualPolarComparison (R x) (Q x)) atTop K

def ExpectedActualVaryingOriginalProjectionsKeepTheirFirstJetsWithOneFixedSmoothComparison : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I]
    (K U : Set E4) (P : ℕ → E4 → AmbientMatrix I) (R Q : E4 → AmbientMatrix I) (ρ : ℝ),
    IsCompact K → IsOpen U → K ⊆ U → 0 ≤ ρ → ρ < 1 →
    (∀ n, ContDiffOn ℝ 1 (P n) U) → ContDiffOn ℝ 1 R U → ContDiffOn ℝ 1 Q U →
    (∀ x ∈ K, ‖R x‖ ≤ 1 ∧ ‖actualPolarTest (R x) (Q x)‖ ≤ ρ) →
    (∀ n x, x ∈ K → ‖P n x‖ ≤ 1 ∧ ‖actualPolarTest (P n x) (Q x)‖ ≤ ρ) →
    TendstoUniformlyOn P R atTop K →
    TendstoUniformlyOn (fun n x => fderiv ℝ (P n) x) (fun x => fderiv ℝ R x) atTop K →
    TendstoUniformlyOn
      (fun n x => fderiv ℝ (fun y => actualPolarComparison (P n y) (Q y)) x)
      (fun x => fderiv ℝ (fun y => actualPolarComparison (R y) (Q y)) x) atTop K

open OriginalAmbientCoulombProjectionHasItsActualInverseRoots
  (inverseRootCoeff
   the_actual_inverse_root_coefficients_give_their_geometric_majorant
   the_actual_inverse_root_converges_in_its_ambient_operator_norm
   the_actual_inverse_root_has_its_quantitative_distance_to_one
   the_actual_inverse_root_has_all_orders_on_its_same_open_ball)

/-! ### Ordered powers and the geometric majorant -/

theorem the_actual_matrix_powers_read_their_ordered_difference :
    ExpectedActualMatrixPowersReadTheirOrderedDifference.{u} := by
  intro I _ _ Z W n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ k ∈ Finset.range n, Z ^ k * (Z - W) * W ^ (n + 1 - 1 - k)) =
          (∑ k ∈ Finset.range n, Z ^ k * (Z - W) * W ^ (n - 1 - k)) * W := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ]
      simp only [mul_assoc]
    rw [hsum, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]
    noncomm_ring

private theorem norm_ambient_one_le {I : Type u} [Fintype I] [DecidableEq I] :
    ‖(1 : AmbientMatrix I)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem norm_power_le_of_norm_le {I : Type u} [Fintype I] [DecidableEq I]
    {Z : AmbientMatrix I} {ρ : ℝ} (hZ : ‖Z‖ ≤ ρ) (n : ℕ) : ‖Z ^ n‖ ≤ ρ ^ n := by
  cases n with
  | zero => simpa only [pow_zero] using (norm_ambient_one_le (I := I))
  | succ n =>
    exact (norm_pow_le' Z (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hZ _)

theorem the_actual_matrix_power_difference_is_bounded_in_the_same_norm :
    ExpectedActualMatrixPowerDifferenceIsBoundedInTheSameNorm.{u} := by
  intro I _ _ Z W ρ n hρ hZ hW
  rw [the_actual_matrix_powers_read_their_ordered_difference I Z W n]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖Z ^ k * (Z - W) * W ^ (n - 1 - k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ρ ^ (n - 1) * ‖Z - W‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := Finset.mem_range.mp hk
      have he : k + (n - 1 - k) = n - 1 := by omega
      calc
        _ ≤ (‖Z ^ k‖ * ‖Z - W‖) * ‖W ^ (n - 1 - k)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (ρ ^ k * ‖Z - W‖) * ρ ^ (n - 1 - k) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_power_le_of_norm_le hZ k) (norm_nonneg _))
            (norm_power_le_of_norm_le hW _) (by positivity) (by positivity)
        _ = _ := by
          rw [show ρ ^ (n - 1) = ρ ^ k * ρ ^ (n - 1 - k) by rw [← pow_add, he]]
          ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private theorem hasSum_geometric_derivative (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ρ ^ (n - 1)) (1 / (1 - ρ)^2) := by
  have hs : Summable (fun n : ℕ => ‖ρ ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg hρ] using summable_geometric_of_lt_one hρ hρ₁
  have hm := hasSum_sum_range_mul_of_summable_norm hs hs
  rw [tsum_geometric_of_lt_one hρ hρ₁, ← pow_two] at hm
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.add_sub_cancel]
  rw [one_div, ← inv_pow]
  have hterm (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), ρ ^ k * ρ ^ (n - k)) = ((n : ℝ) + 1) * ρ ^ n := by
    calc
      _ = ∑ _k ∈ Finset.range (n + 1), ρ ^ n := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range.mp hk
        rw [← pow_add, show k + (n - k) = n by omega]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  simpa only [hterm, Nat.cast_add, Nat.cast_one] using hm

theorem the_actual_inverse_root_is_lipschitz_in_its_same_buffered_spectral_ball :
    ExpectedActualInverseRootIsLipschitzInItsSameBufferedSpectralBall.{u} := by
  intro I _ _ Z W ρ hρ hρ₁ hZ hW
  have hsZ := (the_actual_inverse_root_converges_in_its_ambient_operator_norm
    I Z ρ hρ hZ hρ₁).2.1
  have hsW := (the_actual_inverse_root_converges_in_its_ambient_operator_norm
    I W ρ hρ hW hρ₁).2.1
  have hmajor : HasSum (fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) * ρ ^ (n - 1)) * ‖Z - W‖)
      (rootDifferenceBound ρ * ‖Z - W‖) := by
    have hh := ((hasSum_geometric_derivative ρ hρ hρ₁).mul_left (1 / 2 : ℝ)).mul_right ‖Z - W‖
    convert hh using 1
    simp only [rootDifferenceBound, div_eq_mul_inv, one_mul, _root_.mul_inv_rev]
    ring
  apply (hsZ.sub hsW).norm_le_of_bounded hmajor
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [← smul_sub, norm_smul]
    exact mul_le_mul
      (the_actual_inverse_root_coefficients_give_their_geometric_majorant.2.2.2.2 n)
      (the_actual_matrix_power_difference_is_bounded_in_the_same_norm I Z W ρ (n + 1) hρ hZ hW)
      (norm_nonneg _) (by norm_num) |>.trans_eq (by ring)

private theorem root_difference_nonneg (ρ : ℝ) : 0 ≤ rootDifferenceBound ρ := by
  unfold rootDifferenceBound
  positivity

private theorem root_norm_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    0 ≤ rootNormBound ρ := by
  unfold rootNormBound
  have := sub_nonneg.mpr hρ₁.le
  positivity

theorem the_actual_inverse_root_has_its_uniform_operator_norm_bound :
    ExpectedActualInverseRootHasItsUniformOperatorNormBound.{u} := by
  intro I _ _ Z ρ _hρ hρ₁ hZ
  have hZ₁ := hZ.trans_lt hρ₁
  have hratio : ‖Z‖ / (2 * (1 - ‖Z‖)) ≤ ρ / (2 * (1 - ρ)) :=
    (div_le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hZ₁))
      (mul_pos (by norm_num) (sub_pos.mpr hρ₁))).2 (by nlinarith only [hZ])
  have hdiff := (the_actual_inverse_root_has_its_quantitative_distance_to_one I Z hZ₁).trans hratio
  calc
    ‖actualInverseRoot Z‖ = ‖(actualInverseRoot Z - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖actualInverseRoot Z - 1‖ + ‖(1 : AmbientMatrix I)‖ := norm_add_le _ _
    _ ≤ rootNormBound ρ := by unfold rootNormBound; linarith [norm_ambient_one_le (I := I)]

theorem the_actual_inverse_root_derivative_keeps_its_same_spectral_bound :
    ExpectedActualInverseRootDerivativeKeepsItsSameSpectralBound.{u} := by
  intro I _ _ Z ρ hZ hρ₁
  apply norm_fderiv_le_of_lip' ℝ (root_difference_nonneg ρ)
  have hz : Z ∈ Metric.ball (0 : AmbientMatrix I) ρ := by simpa [Metric.mem_ball] using hZ
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with W hw
  have hW : ‖W‖ ≤ ρ := (show ‖W‖ < ρ by simpa [Metric.mem_ball] using hw).le
  exact the_actual_inverse_root_is_lipschitz_in_its_same_buffered_spectral_ball
    I W Z ρ ((norm_nonneg Z).trans hZ.le) hρ₁ hW hZ.le


/-! ### Stability of the same polar and sign formulas -/

private theorem norm_product_difference {I : Type u} [Fintype I] [DecidableEq I]
    (A B C D : AmbientMatrix I) :
    ‖A * B - C * D‖ ≤ ‖A - C‖ * ‖B‖ + ‖C‖ * ‖B - D‖ := by
  rw [show A * B - C * D = (A - C) * B + C * (B - D) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private theorem offset_difference {M : Type*} [AddCommGroup M] (e a b p r : M) :
    (a + (e - p) - e) - (b + (e - r) - e) = (a - b) + -(p - r) := by
  abel

theorem the_actual_polar_denominators_for_the_same_smooth_projection_stay_close :
    ExpectedActualPolarDenominatorsForTheSameSmoothProjectionStayClose.{u} := by
  intro I _ _ P R Q hP hR
  have he : actualPolarTest P Q - actualPolarTest R Q =
      (P * Q * P - R * Q * R) + (-1 : ℝ) • (P - R) := by
    rw [neg_one_smul]
    exact offset_difference (1 : AmbientMatrix I) (P * Q * P) (R * Q * R) P R
  have hL : ‖P * Q - R * Q‖ ≤ ‖Q‖ * ‖P - R‖ := by
    rw [← sub_mul, mul_comm ‖Q‖]
    exact norm_mul_le _ _
  have hR' : ‖R * Q‖ ≤ ‖Q‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hR)
  have h1 : ‖(P * Q * P - R * Q * R) + (-1 : ℝ) • (P - R)‖ ≤
      ‖P * Q * P - R * Q * R‖ + ‖(-1 : ℝ) • (P - R)‖ :=
    norm_add_le _ _
  have hneg : ‖(-1 : ℝ) • (P - R)‖ = ‖P - R‖ := by
    rw [norm_smul]
    simp
  have hprod : ‖P * Q * P - R * Q * R‖ ≤ ‖P * Q - R * Q‖ * ‖P‖ + ‖R * Q‖ * ‖P - R‖ :=
    norm_product_difference (P * Q) P (R * Q) R
  have h1' : ‖P * Q - R * Q‖ * ‖P‖ ≤ (‖Q‖ * ‖P - R‖) * 1 :=
    mul_le_mul hL hP (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2' : ‖R * Q‖ * ‖P - R‖ ≤ ‖Q‖ * ‖P - R‖ :=
    mul_le_mul_of_nonneg_right hR' (norm_nonneg _)
  rw [he]
  have hsum : ‖(P * Q * P - R * Q * R) + (-1 : ℝ) • (P - R)‖ ≤
      (‖Q‖ * ‖P - R‖) * 1 + ‖Q‖ * ‖P - R‖ + ‖P - R‖ := by
    linarith
  exact hsum.trans_eq (by ring)

theorem the_actual_polar_comparisons_for_the_same_smooth_projection_stay_close :
    ExpectedActualPolarComparisonsForTheSameSmoothProjectionStayClose.{u} := by
  intro I _ _ P R Q ρ hP hR hρ hρ₁ hZ hW
  let A := actualInverseRoot (actualPolarTest P Q)
  let B := actualInverseRoot (actualPolarTest R Q)
  have hA : ‖A‖ ≤ rootNormBound ρ :=
    the_actual_inverse_root_has_its_uniform_operator_norm_bound I _ ρ hρ hρ₁ hZ
  have hAB : ‖A - B‖ ≤ rootDifferenceBound ρ * ((2 * ‖Q‖ + 1) * ‖P - R‖) := by
    apply (the_actual_inverse_root_is_lipschitz_in_its_same_buffered_spectral_ball
      I _ _ ρ hρ hρ₁ hZ hW).trans
    exact mul_le_mul_of_nonneg_left
      (the_actual_polar_denominators_for_the_same_smooth_projection_stay_close I P R Q hP hR)
      (root_difference_nonneg ρ)
  have he : actualPolarComparison P Q - actualPolarComparison R Q = Q * (P * A - R * B) := by
    simp only [actualPolarComparison, A, B, mul_assoc, mul_sub]
  rw [he]
  calc
    _ ≤ ‖Q‖ * ‖P * A - R * B‖ := norm_mul_le _ _
    _ ≤ ‖Q‖ * (‖P - R‖ * ‖A‖ + ‖R‖ * ‖A - B‖) :=
      mul_le_mul_of_nonneg_left (norm_product_difference P A R B) (norm_nonneg _)
    _ ≤ ‖Q‖ * (‖P - R‖ * rootNormBound ρ +
        1 * (rootDifferenceBound ρ * ((2 * ‖Q‖ + 1) * ‖P - R‖))) := by
      gcongr
    _ = _ := by ring

theorem the_actual_sign_projection_retains_the_same_quantitative_stability :
    ExpectedActualSignProjectionRetainsTheSameQuantitativeStability.{u} := by
  intro I _ _ S T ρ M hρ hρ₁ hM hS hT hZ hW
  let A : AmbientMatrix I := (2 : ℝ) • S - 1
  let B : AmbientMatrix I := (2 : ℝ) • T - 1
  let C := actualInverseRoot (signTest S)
  let D := actualInverseRoot (signTest T)
  have hAB : ‖A - B‖ = 2 * ‖S - T‖ := by
    rw [show A - B = (2 : ℝ) • (S - T) by dsimp only [A, B]; module, norm_smul]
    norm_num
  have hTest : ‖signTest S - signTest T‖ ≤ (4 * M) * ‖S - T‖ := by
    rw [show signTest S - signTest T = A * A - B * B by
      change (A * A - 1) - (B * B - 1) = _; abel]
    calc
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := norm_product_difference A A B B
      _ ≤ (2 * ‖S - T‖) * M + M * (2 * ‖S - T‖) := by rw [← hAB]; gcongr
      _ = _ := by ring
  have hC : ‖C‖ ≤ rootNormBound ρ :=
    the_actual_inverse_root_has_its_uniform_operator_norm_bound I _ ρ hρ hρ₁ hZ
  have hCD : ‖C - D‖ ≤ rootDifferenceBound ρ * ((4 * M) * ‖S - T‖) :=
    (the_actual_inverse_root_is_lipschitz_in_its_same_buffered_spectral_ball
      I _ _ ρ hρ hρ₁ hZ hW).trans (mul_le_mul_of_nonneg_left hTest (root_difference_nonneg ρ))
  have he : actualSignProjection S - actualSignProjection T = (1 / 2 : ℝ) • (A * C - B * D) := by
    change (1 / 2 : ℝ) • (1 + A * C) - (1 / 2 : ℝ) • (1 + B * D) = _
    rw [← smul_sub]
    congr 1
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖A - B‖ * ‖C‖ + ‖B‖ * ‖C - D‖) :=
      mul_le_mul_of_nonneg_left (norm_product_difference A C B D) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((2 * ‖S - T‖) * rootNormBound ρ +
        M * (rootDifferenceBound ρ * ((4 * M) * ‖S - T‖))) := by
      rw [← hAB]
      gcongr
    _ = _ := by ring

/-! ### Smooth joint comparison and its ordered chain rule -/

private theorem polar_test_smooth {I : Type u} [Fintype I] [DecidableEq I] :
    ContDiff ℝ ∞ (fun pq : AmbientMatrix I × AmbientMatrix I => actualPolarTest pq.1 pq.2) := by
  have hp : ContDiff ℝ ∞ (fun pq : AmbientMatrix I × AmbientMatrix I => pq.1) := contDiff_fst
  have hq : ContDiff ℝ ∞ (fun pq : AmbientMatrix I × AmbientMatrix I => pq.2) := contDiff_snd
  exact (((hp.mul hq).mul hp).add (contDiff_const.sub hp)).sub contDiff_const

theorem the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain :
    ExpectedActualPolarComparisonIsJointlySmoothOnItsOwnOpenDomain.{u} := by
  intro I _ _ U
  have hTest : ContDiff ℝ ∞ (fun pq : AmbientMatrix I × AmbientMatrix I =>
      actualPolarTest pq.1 pq.2) := polar_test_smooth
  have hU : IsOpen U := isOpen_lt hTest.continuous.norm continuous_const
  have hMap : MapsTo (fun pq : AmbientMatrix I × AmbientMatrix I => actualPolarTest pq.1 pq.2)
      U (Metric.ball 0 1) := fun pq hpq => by
    simpa only [U, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using hpq
  have hC := (the_actual_inverse_root_has_all_orders_on_its_same_open_ball I).2.2
  have hProd : ContDiffOn ℝ ∞ (fun pq : AmbientMatrix I × AmbientMatrix I => pq.2 * pq.1) U :=
    (contDiff_snd.mul contDiff_fst).contDiffOn
  exact ⟨hU, hProd.mul (hC.comp hTest.contDiffOn hMap)⟩

theorem the_actual_polar_comparison_has_its_ordered_first_physical_derivative :
    ExpectedActualPolarComparisonHasItsOrderedFirstPhysicalDerivative.{u} := by
  intro I _ _ P Q x DP DQ Z C hP hQ hZ v
  have hz : Z ∈ Metric.ball (0 : AmbientMatrix I) 1 := by simpa [Metric.mem_ball] using hZ
  have hC := (the_actual_inverse_root_has_all_orders_on_its_same_open_ball I).2.2
  have hRoot : HasFDerivAt (actualInverseRoot (I := I))
      (fderiv ℝ (actualInverseRoot (I := I)) Z) Z :=
    (hC.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hPoly := (((hP.mul' hQ).mul' hP).add (hP.const_sub (1 : AmbientMatrix I))).sub_const 1
  have hLocalRoot := hRoot.comp x hPoly
  have hV := (hQ.mul' hP).mul' hLocalRoot
  have he := congrArg (fun L : E4 →L[ℝ] AmbientMatrix I => L v) hV.fderiv
  change fderiv ℝ (fun y => actualPolarComparison (P y) (Q y)) x v =
    (Q x * P x) * fderiv ℝ (actualInverseRoot (I := I)) Z
      ((P x * Q x) * DP v + (P x * DQ v + DP v * Q x) * P x + -DP v) +
      (Q x * DP v + DQ v * P x) * C at he
  rw [show (P x * Q x) * DP v + (P x * DQ v + DP v * Q x) * P x + -DP v =
    DP v * Q x * P x + P x * DQ v * P x + P x * Q x * DP v - DP v by noncomm_ring] at he
  rw [he, add_comm (Q x * DP v), add_comm]


/-! ### Uniform comparison on the same compact set -/

theorem the_actual_varying_original_projections_converge_with_one_fixed_smooth_comparison :
    ExpectedActualVaryingOriginalProjectionsConvergeWithOneFixedSmoothComparison.{u} := by
  intro I _ _ K P R Q ρ M hρ hρ₁ hM hR hP hConv
  let C := M * (rootNormBound ρ + (2 * M + 1) * rootDifferenceBound ρ)
  have hNorm := root_norm_nonneg hρ hρ₁
  have hDiff := root_difference_nonneg ρ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (n : ℕ) (x : E4) (hx : x ∈ K) :
      ‖actualPolarComparison (P n x) (Q x) - actualPolarComparison (R x) (Q x)‖ ≤
        C * ‖P n x - R x‖ := by
    have h := hR x hx
    have h' := hP n x hx
    apply (the_actual_polar_comparisons_for_the_same_smooth_projection_stay_close
      I (P n x) (R x) (Q x) ρ h'.1 h.2.1 hρ hρ₁ h'.2 h.2.2).trans
    have hQM : ‖Q x‖ ≤ M := h.1
    dsimp only [C]
    gcongr
  rw [Metric.tendstoUniformlyOn_iff] at hConv ⊢
  intro ε hε
  have hden : 0 < C + 1 := by linarith
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε hden
  have hδeq : δ * (C + 1) = ε := div_mul_cancel₀ ε hden.ne'
  filter_upwards [hConv δ hδ] with n hn x hx
  rw [dist_comm, dist_eq_norm]
  have hd : ‖P n x - R x‖ < δ := by simpa only [dist_comm, dist_eq_norm] using hn x hx
  exact (hbound n x hx).trans_lt <|
    (mul_le_mul_of_nonneg_left hd.le hC).trans_lt (by nlinarith only [hδ, hδeq])

private theorem uniform_comp_on_compact_image {X Y A : Type*}
    [MetricSpace X] [ProperSpace X] [UniformSpace Y] {K : Set A}
    {F : ℕ → A → X} {f : A → X} {U : Set X} {g : X → Y}
    (hImage : IsCompact (f '' K)) (hU : IsOpen U) (hSub : f '' K ⊆ U)
    (hg : ContinuousOn g U)
    (hConv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, dist (f x) (F n x) < ε) :
    TendstoUniformlyOn (fun n x => g (F n x)) (fun x => g (f x)) atTop K := by
  have hConvU : TendstoUniformlyOn F f atTop K := Metric.tendstoUniformlyOn_iff.mpr hConv
  obtain ⟨δ, hδ, hSubset⟩ := hImage.exists_cthickening_subset_open hU hSub
  have hLimit (x : A) (hx : x ∈ K) : f x ∈ Metric.cthickening δ (f '' K) :=
    Metric.mem_cthickening_of_dist_le (f x) (f x) δ (f '' K) (mem_image_of_mem f hx)
      (by rw [dist_self]; exact hδ.le)
  have hEventually : ∀ᶠ n in atTop, ∀ x ∈ K, F n x ∈ Metric.cthickening δ (f '' K) := by
    filter_upwards [hConv δ hδ] with n hn x hx
    exact Metric.mem_cthickening_of_dist_le (F n x) (f x) δ (f '' K) (mem_image_of_mem f hx)
      (by rw [dist_comm]; exact (hn x hx).le)
  have hUniform : UniformContinuousOn g (Metric.cthickening δ (f '' K)) :=
    hImage.cthickening.uniformContinuousOn_of_continuous (hg.mono hSubset)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hEventually hLimit hUniform hConvU

theorem the_actual_varying_original_projections_keep_their_first_jets_with_one_fixed_smooth_comparison :
    ExpectedActualVaryingOriginalProjectionsKeepTheirFirstJetsWithOneFixedSmoothComparison.{u} := by
  intro I _ _ K U P R Q ρ hK hU hKU _hρ hρ₁ hP hR hQ hRBound hPBound hConv hDerivConv
  let A := AmbientMatrix I
  let X := A × A
  let L := E4 →L[ℝ] A
  let Data := X × (L × L)
  let G : X → A := fun pq => actualPolarComparison pq.1 pq.2
  let S : Set X := {pq | ‖actualPolarTest pq.1 pq.2‖ < 1}
  let V : Set Data := Prod.fst ⁻¹' S
  let jet : Data → L := fun d => (fderiv ℝ G d.1).comp (d.2.1.prod d.2.2)
  let data (T : E4 → A) (x : E4) : Data := ((T x, Q x), (fderiv ℝ T x, fderiv ℝ Q x))
  have : FiniteDimensional ℝ A := by
    change FiniteDimensional ℝ ((I × Fin 2) → (I × Fin 2) → ℂ)
    infer_instance
  have : FiniteDimensional ℝ L :=
    FiniteDimensional.of_injective
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E4) (F' := A)).symm.toLinearMap
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E4) (F' := A)).symm.injective
  have : ProperSpace Data := FiniteDimensional.proper ℝ Data

  have hSmooth := the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain I
  have hOpenS : IsOpen S := hSmooth.1
  have hG : ContDiffOn ℝ ∞ G S := hSmooth.2
  have hOpenV : IsOpen V := hOpenS.preimage continuous_fst
  have hDG : ContinuousOn (fderiv ℝ G) S :=
    hG.continuousOn_fderiv_of_isOpen hOpenS (by simp)
  have hCompArg : Continuous (fun d : Data => d.2.1.prod d.2.2) :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E4) (F := A) (G := A) ℝ).continuous.comp
      continuous_snd
  have hJet : ContinuousOn jet V :=
    (hDG.comp continuous_fst.continuousOn (fun _ hd => hd)).clm_comp hCompArg.continuousOn

  have hR' : ContinuousOn (fderiv ℝ R) U :=
    hR.continuousOn_fderiv_of_isOpen hU le_rfl
  have hQ' : ContinuousOn (fderiv ℝ Q) U :=
    hQ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDataR : ContinuousOn (data R) U :=
    (hR.continuousOn.prodMk hQ.continuousOn).prodMk (hR'.prodMk hQ')
  have hImage : IsCompact (data R '' K) := hK.image_of_continuousOn (hDataR.mono hKU)
  have hSub : data R '' K ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hRBound x hx).2.trans_lt hρ₁
  have hDataConv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, dist (data R x) (data (P n) x) < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hConv ε hε,
      Metric.tendstoUniformlyOn_iff.mp hDerivConv ε hε] with n hnP hnD x hx
    change dist ((R x, Q x), (fderiv ℝ R x, fderiv ℝ Q x))
      ((P n x, Q x), (fderiv ℝ (P n) x, fderiv ℝ Q x)) < ε
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    exact max_lt (max_lt (hnP x hx) hε) (max_lt (hnD x hx) hε)
  have hUniform := uniform_comp_on_compact_image hImage hOpenV hSub hJet hDataConv
  have hChain (T : E4 → A) (hT : ContDiffOn ℝ 1 T U) (x : E4) (hx : x ∈ K)
      (hSpectral : ‖actualPolarTest (T x) (Q x)‖ < 1) :
      jet (data T x) = fderiv ℝ (fun y => actualPolarComparison (T y) (Q y)) x := by
    have hn := hU.mem_nhds (hKU hx)
    have ht := ((hT.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
    have hq := ((hQ.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
    have hpq : (T x, Q x) ∈ S := hSpectral
    have hg := ((hG.contDiffAt (hOpenS.mem_nhds hpq)).differentiableAt (by simp)).hasFDerivAt
    exact (hg.comp x (ht.prodMk hq)).fderiv.symm
  apply (hUniform.congr (Eventually.of_forall (fun n x hx =>
    hChain (P n) (hP n) x hx ((hPBound n x hx).2.trans_lt hρ₁)))).congr_right
  intro x hx
  exact hChain R hR x hx ((hRBound x hx).2.trans_lt hρ₁)

end KnotHolonomy.ProofExecution20261113.OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
