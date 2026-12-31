import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCocycleHasItsAmbientProjection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Analytic.Binomial

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsActualInverseRoots

universe u v

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (AmbientMatrix deckBlocks)

def inverseRootCoeff (n : ℕ) : ℝ := Ring.choose (-1 / 2 : ℝ) n

def actualInverseRoot {I : Type u} [Fintype I] [DecidableEq I] (Z : AmbientMatrix I) :
    AmbientMatrix I := ∑' n : ℕ, inverseRootCoeff n • Z ^ n

def ExpectedActualInverseRootHasItsOriginalCoefficients : Prop :=
  ∀ n : ℕ, inverseRootCoeff n = (-1 : ℝ) ^ n * (Nat.choose (2 * n) n : ℝ) / 4 ^ n

def ExpectedActualInverseRootCoefficientsGiveTheirGeometricMajorant : Prop :=
  inverseRootCoeff 0 = 1 ∧ inverseRootCoeff 1 = -1 / 2 ∧
  (∀ n : ℕ, inverseRootCoeff (n + 1) =
    - ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) * inverseRootCoeff n) ∧
  (∀ n : ℕ, ‖inverseRootCoeff n‖ ≤ 1) ∧
  (∀ n : ℕ, ‖inverseRootCoeff (n + 1)‖ ≤ (1 / 2 : ℝ))

def ExpectedActualInverseRootCoefficientsSquareToTheAlternatingSeries : Prop :=
  ∀ n : ℕ, (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, inverseRootCoeff ij.1 * inverseRootCoeff ij.2) =
    (-1 : ℝ) ^ n

def ExpectedActualInverseRootConvergesInItsAmbientOperatorNorm : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z : AmbientMatrix I) (ρ : ℝ),
    0 ≤ ρ → ‖Z‖ ≤ ρ → ρ < 1 →
    Summable (fun n : ℕ => ‖inverseRootCoeff n • Z ^ n‖) ∧
    HasSum (fun n : ℕ => inverseRootCoeff n • Z ^ n) (actualInverseRoot Z) ∧
    (∀ n : ℕ, ‖inverseRootCoeff n • Z ^ n‖ ≤ ρ ^ n) ∧
    ∀ N : ℕ, ‖actualInverseRoot Z - ∑ n ∈ Finset.range N, inverseRootCoeff n • Z ^ n‖ ≤
      ρ ^ N / (1 - ρ)

def ExpectedActualInverseRootHasAllOrdersOnItsSameOpenBall : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I],
    let U : Set (AmbientMatrix I) := Metric.ball 0 1
    HasFPowerSeriesOnBall (actualInverseRoot (I := I))
      (binomialSeries (AmbientMatrix I) (-1 / 2 : ℝ)) 0 1 ∧
    AnalyticOnNhd ℝ (actualInverseRoot (I := I)) U ∧
    ContDiffOn ℝ ∞ (actualInverseRoot (I := I)) U

def ExpectedActualInverseRootKeepsTheSameCommutingMatrix : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z A : AmbientMatrix I),
    ‖Z‖ < 1 → A * Z = Z * A →
    actualInverseRoot Z * A = A * actualInverseRoot Z

def ExpectedActualInverseRootRespectsItsRealAlgebraAction : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I]
      (J : AmbientMatrix I →ₐ[ℝ] AmbientMatrix I) (Z : AmbientMatrix I),
    Continuous J → ‖Z‖ < 1 → ‖J Z‖ < 1 →
    actualInverseRoot (J Z) = J (actualInverseRoot Z)

def ExpectedActualInverseRootCarriesItsOriginalAdjoint : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z : AmbientMatrix I),
    ‖Z‖ < 1 → actualInverseRoot Zᴴ = (actualInverseRoot Z)ᴴ ∧
    (Zᴴ = Z → (actualInverseRoot Z)ᴴ = actualInverseRoot Z)

def ExpectedActualInverseRootCarriesItsOriginalDeckBlocks : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : Equiv.Perm I)
      (w : I → E4 → SU2) (x : E4) (Z : AmbientMatrix I),
    let B := deckBlocks p w x
    ‖Z‖ < 1 → Bᴴ * B = 1 → B * Bᴴ = 1 →
    ‖B * Z * Bᴴ‖ < 1 ∧
    actualInverseRoot (B * Z * Bᴴ) = B * actualInverseRoot Z * Bᴴ

def ExpectedActualInverseRootSquaresAgainstTheSameDenominator : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z : AmbientMatrix I),
    ‖Z‖ < 1 →
    let C := actualInverseRoot Z
    (1 + Z) * (C * C) = 1 ∧ (C * C) * (1 + Z) = 1 ∧ C * (1 + Z) * C = 1

def ExpectedActualInverseRootHasItsQuantitativeDistanceToOne : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z : AmbientMatrix I),
    ‖Z‖ < 1 → ‖actualInverseRoot Z - 1‖ ≤ ‖Z‖ / (2 * (1 - ‖Z‖))

def ExpectedActualSignDenominatorGetsItsExactInverseRoot : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (B : AmbientMatrix I),
    let Z := B * B - 1
    let C := actualInverseRoot Z
    Bᴴ = B → ‖Z‖ < (17 / 64 : ℝ) →
    Cᴴ = C ∧ C * B = B * C ∧ (B * B) * (C * C) = 1 ∧ ‖C - 1‖ < (1 / 4 : ℝ)

def ExpectedActualPolarDenominatorGetsItsExactInverseRoot : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q : AmbientMatrix I),
    let D := P * Q * P + (1 - P)
    let R := actualInverseRoot (D - 1)
    Pᴴ = P → P * P = P → Qᴴ = Q → ‖D - 1‖ < 1 →
    Rᴴ = R ∧ R * P = P * R ∧ R * D * R = 1

/-! ### The actual half-integer coefficients -/

private theorem choose_step (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose a (n + 1) = (a - n) * Ring.choose a n := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose a (n+1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul,
    Ring.descPochhammer_eq_factorial_smul_choose, Nat.factorial_succ] at h
  have h₁ : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have heval : (Polynomial.X - (n : Polynomial ℤ)).smeval a = a - n := by simp [Polynomial.smeval_natCast]
  rw [heval] at h
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  apply mul_right_cancel₀ h₁
  linear_combination -h

private theorem coeff_step (n : ℕ) :
    inverseRootCoeff (n + 1) =
      - ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) * inverseRootCoeff n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h := choose_step (-1 / 2 : ℝ) n
  change ((n : ℝ) + 1) * inverseRootCoeff (n+1) = _ at h
  change _ = (-1 / 2 - (n : ℝ)) * inverseRootCoeff n at h
  apply mul_left_cancel₀ hn
  calc
    _ = (-1 / 2 - (n : ℝ)) * inverseRootCoeff n := h
    _ = _ := by field_simp; ring

private theorem central_step (n : ℕ) :
    ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

theorem the_actual_inverse_root_has_its_original_coefficients :
    ExpectedActualInverseRootHasItsOriginalCoefficients := by
  intro n
  induction n with
  | zero => simp [inverseRootCoeff]
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcentral : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) / ((n : ℝ) + 1) := by
      apply (eq_div_iff hn).2
      rw [mul_comm]
      exact central_step n
    rw [coeff_step, ih, pow_succ (-1 : ℝ) n, pow_succ (4 : ℝ) n, hcentral]
    field_simp
    ring

theorem the_actual_inverse_root_coefficients_give_their_geometric_majorant :
    ExpectedActualInverseRootCoefficientsGiveTheirGeometricMajorant := by
  have hzero : inverseRootCoeff 0 = 1 := by simp [inverseRootCoeff]
  have hone : inverseRootCoeff 1 = -1 / 2 := by simp [inverseRootCoeff]
  have hratio (n : ℕ) : ‖- ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)))‖ ≤ 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hmono (n : ℕ) : ‖inverseRootCoeff (n + 1)‖ ≤ ‖inverseRootCoeff n‖ := by
    rw [coeff_step, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hratio n)
  have half_bound (n : ℕ) : ‖inverseRootCoeff (n + 1)‖ ≤ (1 / 2 : ℝ) := by
    induction n with
    | zero => norm_num [hone]
    | succ n hn => exact (hmono (n+1)).trans hn
  refine ⟨hzero, hone, coeff_step, ?_, half_bound⟩
  intro n
  cases n with
  | zero => simp [hzero]
  | succ n => exact (half_bound n).trans (by norm_num)

private theorem choose_negative_one (n : ℕ) : Ring.choose (-1 : ℝ) n = (-1 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [choose_step, ih, pow_succ]
    ring

theorem the_actual_inverse_root_coefficients_square_to_the_alternating_series :
    ExpectedActualInverseRootCoefficientsSquareToTheAlternatingSeries := by
  intro n
  have h := Ring.add_choose_eq (r := (-1 / 2 : ℝ)) (s := (-1 / 2 : ℝ)) n (Commute.refl _)
  change Ring.choose ((-1 / 2 : ℝ) + (-1 / 2 : ℝ)) n =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, inverseRootCoeff ij.1 * inverseRootCoeff ij.2 at h
  rw [← h, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num, choose_negative_one]

/-! ### Absolute convergence and the same analytic open ball -/

private theorem norm_one_ambient_le {I : Type u} [Fintype I] [DecidableEq I] :
    ‖(1 : AmbientMatrix I)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem norm_ambient_pow_le {I : Type u} [Fintype I] [DecidableEq I]
    (Z : AmbientMatrix I) (n : ℕ) : ‖Z^n‖ ≤ ‖Z‖^n := by
  cases n with
  | zero => simpa only [pow_zero] using (norm_one_ambient_le (I := I))
  | succ n => exact norm_pow_le' Z (Nat.succ_pos n)

private theorem geometric_term_bound {I : Type u} [Fintype I] [DecidableEq I]
    (Z : AmbientMatrix I) {ρ : ℝ} (hρ : ‖Z‖ ≤ ρ) (n : ℕ) :
    ‖inverseRootCoeff n • Z ^ n‖ ≤ ρ ^ n := by
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (the_actual_inverse_root_coefficients_give_their_geometric_majorant.2.2.2.1 n)).trans
      ((norm_ambient_pow_le Z n).trans (pow_le_pow_left₀ (norm_nonneg _) hρ _))

private theorem norm_inverse_terms_summable {I : Type u} [Fintype I] [DecidableEq I]
    {Z : AmbientMatrix I} (hZ : ‖Z‖ < 1) :
    Summable (fun n : ℕ => ‖inverseRootCoeff n • Z ^ n‖) :=
  (summable_geometric_of_lt_one (norm_nonneg _) hZ).of_nonneg_of_le
    (fun _ => norm_nonneg _) (geometric_term_bound Z le_rfl)

private theorem inverse_root_tail {I : Type u} [Fintype I] [DecidableEq I]
    (Z : AmbientMatrix I) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hZρ : ‖Z‖ ≤ ρ) (hρ1 : ρ < 1)
    (N : ℕ) (hc : 0 ≤ c) (hcoeff : ∀ n : ℕ, ‖inverseRootCoeff (n + N)‖ ≤ c) :
    ‖actualInverseRoot Z - ∑ n ∈ Finset.range N, inverseRootCoeff n • Z ^ n‖ ≤
      c * (ρ ^ N / (1 - ρ)) := by
  let f (n : ℕ) := inverseRootCoeff n • Z ^ n
  have hs := norm_inverse_terms_summable (hZρ.trans_lt hρ1)
  have hf : Summable f := hs.of_norm
  have hh (n : ℕ) : ‖f (n + N)‖ ≤ (c * ρ^N) * ρ^n := by
    rw [show (c * ρ^N) * ρ^n = c * ρ^(n + N) by rw [pow_add]; ring]
    dsimp only [f]
    rw [norm_smul]
    exact mul_le_mul (hcoeff n)
      ((norm_ambient_pow_le Z (n+N)).trans (pow_le_pow_left₀ (norm_nonneg _) hZρ _))
      (norm_nonneg _) hc
  have hg : Summable (fun n : ℕ => (c * ρ^N) * ρ^n) :=
    (summable_geometric_of_lt_one hρ hρ1).mul_left _
  have ht : Summable (fun n : ℕ => ‖f (n + N)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  have hsum : actualInverseRoot Z - ∑ n ∈ Finset.range N, f n = ∑' n, f (n + N) := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (hf.sum_add_tsum_nat_add N).symm
  change ‖actualInverseRoot Z - ∑ n ∈ Finset.range N, f n‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑' n, ‖f (n + N)‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' n : ℕ, (c * ρ^N) * ρ^n := ht.tsum_le_tsum hh hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ hρ1, div_eq_mul_inv, mul_assoc]

theorem the_actual_inverse_root_converges_in_its_ambient_operator_norm :
    ExpectedActualInverseRootConvergesInItsAmbientOperatorNorm.{u} := by
  intro I _ _ Z ρ hρ hZρ hρ1
  have hs := norm_inverse_terms_summable (hZρ.trans_lt hρ1)
  refine ⟨hs, hs.of_norm.hasSum, geometric_term_bound Z hZρ, fun N => ?_⟩
  simpa only [one_mul] using inverse_root_tail Z hρ hZρ hρ1 N zero_le_one
    (fun n => the_actual_inverse_root_coefficients_give_their_geometric_majorant.2.2.2.1 (n+N))

theorem the_actual_inverse_root_has_all_orders_on_its_same_open_ball :
    ExpectedActualInverseRootHasAllOrdersOnItsSameOpenBall.{u} := by
  intro I _ _ U
  let p := binomialSeries (AmbientMatrix I) (-1 / 2 : ℝ)
  have hr : 1 ≤ p.radius := by
    change ((1 : NNReal) : ENNReal) ≤ p.radius
    refine p.le_radius_of_bound (max ‖p 0‖ 1) (fun n => ?_)
    simp only [NNReal.coe_one, one_pow, mul_one]
    cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      have hn := FormalMultilinearSeries.ofScalars_norm_le (AmbientMatrix I) inverseRootCoeff
        (n+1) (Nat.succ_pos n)
      exact hn.trans ((the_actual_inverse_root_coefficients_give_their_geometric_majorant.2.2.2.1
        (n+1)).trans (le_max_right _ _))
  have hp : HasFPowerSeriesOnBall (actualInverseRoot (I := I)) p 0 1 := by
    refine ⟨hr, by simp, fun {y} hy => ?_⟩
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal] at hy
    have hY : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hy
    have h : HasSum (fun n : ℕ => inverseRootCoeff n • y ^ n) (actualInverseRoot y) :=
      (norm_inverse_terms_summable hY).of_norm.hasSum
    simpa only [p, binomialSeries_apply, List.ofFn_const, List.prod_replicate, inverseRootCoeff,
      zero_add] using h
  have ha := hp.analyticOnNhd
  rw [← ENNReal.ofReal_one, Metric.eball_ofReal] at ha
  exact ⟨hp, ha, ha.contDiffOn_of_completeSpace⟩

/-! ### Naturality in the same operator norm -/

theorem the_actual_inverse_root_keeps_the_same_commuting_matrix :
    ExpectedActualInverseRootKeepsTheSameCommutingMatrix.{u} := by
  intro I _ _ Z A hZ hAZ
  let f (n : ℕ) := inverseRootCoeff n • Z ^ n
  have hf : HasSum f (actualInverseRoot Z) := (norm_inverse_terms_summable hZ).of_norm.hasSum
  have hterm (n : ℕ) : f n * A = A * f n := by
    change (inverseRootCoeff n • Z ^ n) * A = A * (inverseRootCoeff n • Z ^ n)
    rw [Matrix.smul_mul, Matrix.mul_smul, ((show Commute A Z from hAZ).pow_right n).eq]
  exact (hf.mul_right A).tsum_eq.symm.trans ((tsum_congr hterm).trans (hf.mul_left A).tsum_eq)

theorem the_actual_inverse_root_respects_its_real_algebra_action :
    ExpectedActualInverseRootRespectsItsRealAlgebraAction.{u} := by
  intro I _ _ J Z hJ hZ _
  have h : HasSum (fun n : ℕ => inverseRootCoeff n • Z ^ n) (actualInverseRoot Z) :=
    (norm_inverse_terms_summable hZ).of_norm.hasSum
  have hmap : HasSum (fun n : ℕ => J (inverseRootCoeff n • Z ^ n)) (J (actualInverseRoot Z)) :=
    h.map J.toAddMonoidHom hJ
  change (∑' n : ℕ, inverseRootCoeff n • (J Z) ^ n) = _
  simpa only [map_smul, map_pow] using hmap.tsum_eq

theorem the_actual_inverse_root_carries_its_original_adjoint :
    ExpectedActualInverseRootCarriesItsOriginalAdjoint.{u} := by
  intro I _ _ Z hZ
  let adj : AmbientMatrix I →L[ℝ] AmbientMatrix I :=
    (starL ℝ (A := AmbientMatrix I)).toContinuousLinearEquiv.toContinuousLinearMap
  have h : HasSum (fun n : ℕ => inverseRootCoeff n • Z ^ n) (actualInverseRoot Z) :=
    (norm_inverse_terms_summable hZ).of_norm.hasSum
  have hmap : HasSum (fun n : ℕ => (inverseRootCoeff n • Z ^ n)ᴴ) (actualInverseRoot Z)ᴴ :=
    h.map adj.toAddMonoidHom adj.continuous
  have heq : actualInverseRoot Zᴴ = (actualInverseRoot Z)ᴴ := by
    change (∑' n : ℕ, inverseRootCoeff n • (Zᴴ) ^ n) = _
    simpa only [Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_pow] using hmap.tsum_eq
  exact ⟨heq, fun hz => by rw [hz] at heq; exact heq.symm⟩

private theorem unitary_opNorm_le_one {I : Type u} [Fintype I] [DecidableEq I]
    (B : AmbientMatrix I) (hB : Bᴴ * B = 1) : ‖B‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self B
  rw [hB] at h
  have h1 : ‖(1 : AmbientMatrix I)‖ ≤ 1 := norm_one_ambient_le
  by_contra! hb
  nlinarith [mul_pos (zero_lt_one.trans hb) (sub_pos.2 hb)]

private def deckAlgebraHom {I : Type u} [Fintype I] [DecidableEq I]
    (B : AmbientMatrix I) (hB : Bᴴ * B = 1) (hB' : B * Bᴴ = 1) :
    AmbientMatrix I →ₐ[ℝ] AmbientMatrix I where
  toFun Z := B * Z * Bᴴ
  map_zero' := by simp
  map_one' := by simpa only [mul_one] using hB'
  map_add' X Y := by simp only [mul_add, add_mul]
  map_mul' X Y := by
    calc
      _ = B * X * (Bᴴ * B) * Y * Bᴴ := by rw [hB, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, hB']

theorem the_actual_inverse_root_carries_its_original_deck_blocks :
    ExpectedActualInverseRootCarriesItsOriginalDeckBlocks.{u} := by
  intro I _ _ p w x Z B hZ hB hB'
  have hb := unitary_opNorm_le_one B hB
  have hbn : ‖Bᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hnear : ‖B * Z * Bᴴ‖ < 1 := by
    refine (norm_mul_le _ _).trans_lt ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) hbn).trans_lt ?_
    exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hZ)
  have hcont : Continuous (deckAlgebraHom B hB hB') :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact ⟨hnear, the_actual_inverse_root_respects_its_real_algebra_action I
    (deckAlgebraHom B hB hB') Z hcont hZ hnear⟩

/-! ### The Cauchy product and its exact geometric inverse -/

private theorem inverse_root_square_series {I : Type u} [Fintype I] [DecidableEq I]
    (Z : AmbientMatrix I) (hZ : ‖Z‖ < 1) :
    actualInverseRoot Z * actualInverseRoot Z = ∑' n : ℕ, (-Z)^n := by
  let f (n : ℕ) := inverseRootCoeff n • Z ^ n
  have hs : Summable (fun n => ‖f n‖) := norm_inverse_terms_summable hZ
  change (∑' n, f n) * (∑' n, f n) = _
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  apply tsum_congr
  intro n
  calc
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (inverseRootCoeff ij.1 * inverseRootCoeff ij.2) • Z^n := by
      apply Finset.sum_congr rfl
      intro ij hij
      have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      simp only [f, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, he]
      rw [mul_comm (inverseRootCoeff ij.2) (inverseRootCoeff ij.1)]
    _ = (-Z)^n := by
      rw [← Finset.sum_smul, the_actual_inverse_root_coefficients_square_to_the_alternating_series n]
      rw [← neg_one_smul ℝ Z, smul_pow]

theorem the_actual_inverse_root_squares_against_the_same_denominator :
    ExpectedActualInverseRootSquaresAgainstTheSameDenominator.{u} := by
  intro I _ _ Z hZ C
  have hC : C * C = ∑' n : ℕ, (-Z)^n := inverse_root_square_series Z hZ
  have hg := summable_geometric_of_norm_lt_one (x := -Z) (by rwa [norm_neg])
  have hLeft : (1 + Z) * (C * C) = 1 := by
    rw [hC, ← sub_neg_eq_add]
    exact hg.one_sub_mul_tsum_pow
  have hRight : (C * C) * (1 + Z) = 1 := by
    rw [hC, ← sub_neg_eq_add]
    exact hg.tsum_pow_mul_one_sub
  have hCom : C * Z = Z * C := the_actual_inverse_root_keeps_the_same_commuting_matrix I Z Z hZ rfl
  refine ⟨hLeft, hRight, ?_⟩
  have hAdd : C * (1 + Z) = (1 + Z) * C := by
    simp only [mul_add, add_mul, mul_one, one_mul, hCom]
  rw [hAdd, mul_assoc, hLeft]

theorem the_actual_inverse_root_has_its_quantitative_distance_to_one :
    ExpectedActualInverseRootHasItsQuantitativeDistanceToOne.{u} := by
  intro I _ _ Z hZ
  have hh := inverse_root_tail Z (norm_nonneg Z) le_rfl hZ 1
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    the_actual_inverse_root_coefficients_give_their_geometric_majorant.2.2.2.2
  have hzero := the_actual_inverse_root_coefficients_give_their_geometric_majorant.1
  simp only [Finset.sum_range_one, hzero, one_smul, pow_zero, pow_one] at hh
  have he : (1 / 2 : ℝ) * (‖Z‖ / (1 - ‖Z‖)) = ‖Z‖ / (2 * (1 - ‖Z‖)) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  exact he ▸ hh

/-! ### The exact inputs to the sign and polar steps -/

theorem the_actual_sign_denominator_gets_its_exact_inverse_root :
    ExpectedActualSignDenominatorGetsItsExactInverseRoot.{u} := by
  intro I _ _ B Z C hB hnear
  have hZ : ‖Z‖ < 1 := hnear.trans (by norm_num)
  have hZstar : Zᴴ = Z := by
    simp only [Z, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hB, Matrix.conjTranspose_one]
  have hComm : B * Z = Z * B := by
    simp only [Z, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
  have hSum : 1 + Z = B * B := by dsimp only [Z]; abel
  have hC := the_actual_inverse_root_squares_against_the_same_denominator I Z hZ
  refine ⟨(the_actual_inverse_root_carries_its_original_adjoint I Z hZ).2 hZstar,
    the_actual_inverse_root_keeps_the_same_commuting_matrix I Z B hZ hComm,
    hSum ▸ hC.1, ?_⟩
  refine (the_actual_inverse_root_has_its_quantitative_distance_to_one I Z hZ).trans_lt ?_
  apply (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.2 hZ))).2
  linarith

theorem the_actual_polar_denominator_gets_its_exact_inverse_root :
    ExpectedActualPolarDenominatorGetsItsExactInverseRoot.{u} := by
  intro I _ _ P Q D R hP hPP hQ hD
  have hstar : (D - 1)ᴴ = D - 1 := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_one, hP, hQ, mul_assoc]
  have hLeft : P * (P * Q * P) = P * Q * P := by
    calc
      _ = (P * P) * Q * P := by simp only [mul_assoc]
      _ = _ := by rw [hPP]
  have hRight : (P * Q * P) * P = P * Q * P := by rw [mul_assoc (P * Q), hPP]
  have hComm : P * (D - 1) = (D - 1) * P := by
    simp only [D, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hLeft, hRight]
  have hOne : 1 + (D - 1) = D := by abel
  refine ⟨(the_actual_inverse_root_carries_its_original_adjoint I (D - 1) hD).2 hstar,
    the_actual_inverse_root_keeps_the_same_commuting_matrix I (D - 1) P hD hComm, ?_⟩
  have h := (the_actual_inverse_root_squares_against_the_same_denominator I (D - 1) hD).2.2
  rw [hOne] at h
  exact h

end KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsActualInverseRoots
