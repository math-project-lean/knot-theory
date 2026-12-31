import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights
import Mathlib.Analysis.Calculus.SmoothSeries
noncomputable section
open Set Function Filter
open scoped BigOperators ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedPerturbationHasItsPhysicalC2Series

universe u v w
open OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights in
/-- The same allowed countable atoms define an operator-valued C² physical perturbation.
The derivatives through order two are termwise sums with uniform geometric tails. -/
theorem the_same_weighted_perturbation_has_its_actual_c2_series_and_uniform_tails :
  ∀ (X : Type u) (A : Type v) (Y : Type w)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (allowed : Submodule ℝ A) (atom : ℕ → A) (tame : ℕ → ℕ → ℝ)
    (evaluate : X → A →L[ℝ] Y),
  let P := lp (fun _ : ℕ => ℝ) 2
  let coordinate := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2
  let decay := fun n : ℕ => (1 / 2 : ℝ) ^ n
  let atomValue := fun n x => evaluate x (atom n)
  IsClosed (allowed : Set A) →
  (∀ n, atom n ∈ allowed) →
  (∀ j n, 0 ≤ tame j n) →
  (∀ n, ContDiff ℝ 2 (atomValue n)) →
  (∀ (j n : ℕ) (x : X), j ≤ 2 →
    ‖iteratedFDeriv ℝ j (atomValue n) x‖ ≤ tame j n) →
  ∃ (scale : ℕ → ℝ) (extension : P →L[ℝ] A) (finite : ℕ → P →L[ℝ] A),
    let wgt := fun n => decay n * scale n
    let atomOperator := fun n x => (coordinate n).smulRight (wgt n • atomValue n x)
    let full := fun x => (evaluate x).comp extension
    let truncation := fun N x => (evaluate x).comp (finite N)
    (∀ n, 0 < scale n ∧ scale n ≤ 1) ∧
    (∀ p : P, extension p ∈ allowed) ∧
    (∀ N p, finite N p ∈ allowed) ∧
    (∀ n, extension (lp.single 2 n (wgt n)⁻¹) = atom n) ∧
    (∀ j, Summable (fun n => wgt n * tame j n)) ∧
    (∀ x, HasSum (fun n => atomOperator n x) (full x)) ∧
    (∀ N x, truncation N x = ∑ n ∈ Finset.range N, atomOperator n x) ∧
    ContDiff ℝ 2 full ∧ (∀ N, ContDiff ℝ 2 (truncation N)) ∧
    ContDiff ℝ 2 (fun xp : X × P => full xp.1 xp.2) ∧
    (∀ (j : ℕ) (x : X), j ≤ 2 →
      HasSum (fun n => iteratedFDeriv ℝ j (atomOperator n) x)
        (iteratedFDeriv ℝ j full x)) ∧
    ∀ (j N : ℕ) (x : X), j ≤ 2 → j ≤ N →
      ‖iteratedFDeriv ℝ j full x - iteratedFDeriv ℝ j (truncation N) x‖ ≤ 2 * decay N := by
  intro X A Y _ _ _ _ _ _ _ _ allowed atom tame evaluate P coordinate decay atomValue
    hClosed hAtom hTame hSmooth hControl
  obtain ⟨scale, extension, finite, hScale, hTailControl, hTameSum, _, _, hExtension,
    hFinite, hRecovery, _⟩ :=
    the_same_countable_relative_atoms_have_positive_tame_weights_and_uniform_tails
      A allowed atom tame hClosed hAtom hTame
  let wgt : ℕ → ℝ := fun n => decay n * scale n
  let atomOperator : ℕ → X → P →L[ℝ] Y :=
    fun n x => (coordinate n).smulRight (wgt n • atomValue n x)
  let full : X → P →L[ℝ] Y := fun x => (evaluate x).comp extension
  let truncation : ℕ → X → P →L[ℝ] Y := fun N x => (evaluate x).comp (finite N)
  let lift : ℕ → Y →L[ℝ] (P →L[ℝ] Y) := fun n =>
    (ContinuousLinearMap.smulRightL ℝ P Y (coordinate n)).comp
      (wgt n • ContinuousLinearMap.id ℝ Y)
  have hWeightNonneg (n : ℕ) : 0 ≤ wgt n :=
    mul_nonneg (pow_nonneg (by norm_num) n) (hScale n).1.le
  have hCoordinate (n : ℕ) : ‖coordinate n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) p n
  have hLiftNorm (n : ℕ) : ‖lift n‖ ≤ wgt n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hWeightNonneg n)
    intro y
    change ‖(coordinate n).smulRight (wgt n • y)‖ ≤ wgt n * ‖y‖
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (hWeightNonneg n)]
    exact mul_le_of_le_one_left (mul_nonneg (hWeightNonneg n) (norm_nonneg y)) (hCoordinate n)
  have hLiftEq (n : ℕ) : atomOperator n = lift n ∘ atomValue n := rfl
  have hOperatorSmooth (n : ℕ) : ContDiff ℝ 2 (atomOperator n) := by
    rw [hLiftEq n]
    exact (lift n).contDiff.comp (hSmooth n)
  have hDerivativeBound (j n : ℕ) (x : X) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (atomOperator n) x‖ ≤ wgt n * tame j n := by
    rw [hLiftEq n]
    calc
      ‖iteratedFDeriv ℝ j (lift n ∘ atomValue n) x‖ ≤
          ‖lift n‖ * ‖iteratedFDeriv ℝ j (atomValue n) x‖ :=
        (lift n).norm_iteratedFDeriv_comp_left (hSmooth n).contDiffAt (by exact_mod_cast hj)
      _ ≤ wgt n * tame j n :=
        mul_le_mul (hLiftNorm n) (hControl j n x hj) (norm_nonneg _) (hWeightNonneg n)

  -- Applying the operator series to a parameter recovers the parent's actual atom series.
  have hTermApply (n : ℕ) (x : X) (p : P) :
      atomOperator n x p = evaluate x ((wgt n * p n) • atom n) := by
    change p n • (wgt n • evaluate x (atom n)) = _
    rw [map_smul, smul_smul, mul_comm (p n) (wgt n)]
  have hFullSum (x : X) : HasSum (fun n => atomOperator n x) (full x) := by
    have hNorm (n : ℕ) : ‖atomOperator n x‖ ≤ wgt n * tame 0 n := by
      simpa only [norm_iteratedFDeriv_zero] using hDerivativeBound 0 n x (by decide)
    have hSum : Summable (fun n => atomOperator n x) :=
      Summable.of_norm_bounded (hTameSum 0) hNorm
    have hValue : (∑' n, atomOperator n x) = full x := by
      apply ContinuousLinearMap.ext
      intro p
      have hLeft := (ContinuousLinearMap.apply ℝ Y p).hasSum hSum.hasSum
      have hRight : HasSum (fun n => atomOperator n x p) (full x p) := by
        simpa only [hTermApply, full, ContinuousLinearMap.comp_apply] using
          (evaluate x).hasSum (hExtension p).1
      exact hLeft.unique hRight
    rw [← hValue]
    exact hSum.hasSum
  have hFiniteValue (N : ℕ) (x : X) :
      truncation N x = ∑ n ∈ Finset.range N, atomOperator n x := by
    apply ContinuousLinearMap.ext
    intro p
    change evaluate x (finite N p) = (∑ n ∈ Finset.range N, atomOperator n x) p
    rw [(hFinite N p).1, map_sum, sum_apply]
    simp only [hTermApply]
    rfl
  have hFullEq : (fun x => ∑' n, atomOperator n x) = full :=
    funext fun x => (hFullSum x).tsum_eq
  have hFiniteEq (N : ℕ) : truncation N = fun x => ∑ n ∈ Finset.range N, atomOperator n x :=
    funext (hFiniteValue N)

  have hFullSmooth : ContDiff ℝ 2 full := by
    rw [← hFullEq]
    exact contDiff_tsum (N := 2) hOperatorSmooth (fun j _ => hTameSum j)
      (fun j n x hj => hDerivativeBound j n x (by exact_mod_cast hj))
  have hFiniteSmooth (N : ℕ) : ContDiff ℝ 2 (truncation N) := by
    rw [hFiniteEq N]
    exact ContDiff.sum fun n _ => hOperatorSmooth n
  have hJointSmooth : ContDiff ℝ 2 (fun xp : X × P => full xp.1 xp.2) :=
    (hFullSmooth.comp contDiff_fst).clm_apply contDiff_snd
  have hDerivativeSum (j : ℕ) (x : X) (hj : j ≤ 2) :
      HasSum (fun n => iteratedFDeriv ℝ j (atomOperator n) x) (iteratedFDeriv ℝ j full x) := by
    rw [← hFullEq, iteratedFDeriv_tsum_apply (N := 2) hOperatorSmooth
      (fun k _ => hTameSum k)
      (fun k n y hk => hDerivativeBound k n y (by exact_mod_cast hk)) (by exact_mod_cast hj)]
    exact (Summable.of_norm_bounded (hTameSum j) fun n => hDerivativeBound j n x hj).hasSum

  -- Subtract the exact finite derivative sum before bounding the remaining terms.
  have hGeometricSum : Summable decay :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hGeometricValue : (∑' n, decay n) = 2 := by
    dsimp [decay]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hUniformTail (j N : ℕ) (x : X) (hj : j ≤ 2) (hjN : j ≤ N) :
      ‖iteratedFDeriv ℝ j full x - iteratedFDeriv ℝ j (truncation N) x‖ ≤ 2 * decay N := by
    let derivative := fun n => iteratedFDeriv ℝ j (atomOperator n) x
    have hSum : Summable derivative := (hDerivativeSum j x hj).summable
    have hPartial : iteratedFDeriv ℝ j (truncation N) x =
        ∑ n ∈ Finset.range N, derivative n := by
      rw [hFiniteEq N]
      exact iteratedFDeriv_fun_sum_apply fun n _ =>
        ((hOperatorSmooth n).of_le (by exact_mod_cast hj)).contDiffAt
    have hTailEq : iteratedFDeriv ℝ j full x - iteratedFDeriv ℝ j (truncation N) x =
        ∑' n, derivative (n + N) := by
      rw [← (hDerivativeSum j x hj).tsum_eq, hPartial, ← hSum.sum_add_tsum_nat_add N,
        add_sub_cancel_left]
    have hTailBound (n : ℕ) : ‖derivative (n + N)‖ ≤ decay (n + N) :=
      (hDerivativeBound j (n + N) x hj).trans (hTailControl j (n + N) (by omega))
    have hTailGeometric : Summable (fun n : ℕ => decay (n + N)) :=
      (summable_nat_add_iff N).2 hGeometricSum
    have hTailNorm : Summable (fun n : ℕ => ‖derivative (n + N)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTailBound hTailGeometric
    have hTailValue : (∑' n : ℕ, decay (n + N)) = 2 * decay N := by
      have hFactor : (fun n : ℕ => decay (n + N)) = fun n => decay n * decay N :=
        funext fun n => pow_add (1 / 2 : ℝ) n N
      rw [hFactor, tsum_mul_right, hGeometricValue]
    rw [hTailEq]
    exact (norm_tsum_le_tsum_norm hTailNorm).trans
      ((Summable.tsum_le_tsum hTailBound hTailNorm hTailGeometric).trans_eq hTailValue)
  exact ⟨scale, extension, finite, fun n => ⟨(hScale n).1, (hScale n).2.1⟩,
    fun p => (hExtension p).2, fun N p => (hFinite N p).2, fun n => (hRecovery n).2,
    hTameSum, hFullSum, hFiniteValue, hFullSmooth, hFiniteSmooth, hJointSmooth,
    hDerivativeSum, hUniformTail⟩
end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedPerturbationHasItsPhysicalC2Series
