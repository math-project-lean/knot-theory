import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsolutePerturbationsHaveUniformTails
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section
open Set Function Filter
open scoped BigOperators _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights
universe v

/-- Every countable family of atoms in a closed allowed subspace with countably many nonnegative
tame controls admits explicit positive diagonal weights `w n = (1/2)^n * scale n` controlling all
tame sequences simultaneously and inducing an `ℓ²`-parametrized extension via published AGY109
that recovers every atom on unit coordinates with geometric operator-norm and detector tails. -/
theorem the_same_countable_relative_atoms_have_positive_tame_weights_and_uniform_tails :
∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (allowed : Submodule ℝ Y) (atom : ℕ → Y) (tame : ℕ → ℕ → ℝ),
    let P := lp (fun _ : ℕ => ℝ) 2
    let coordinate := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2
    let decay := fun n : ℕ => (1 / 2 : ℝ) ^ n
    IsClosed (allowed : Set Y) →
    (∀ n, atom n ∈ allowed) →
    (∀ j n, 0 ≤ tame j n) →
    ∃ (scale : ℕ → ℝ) (extension : P →L[ℝ] Y) (finite : ℕ → P →L[ℝ] Y),
      let w := fun n => decay n * scale n
      (∀ n, 0 < scale n ∧ scale n ≤ 1 ∧ ‖scale n • atom n‖ ≤ 1) ∧
      (∀ j n, j ≤ n → w n * tame j n ≤ decay n) ∧
      (∀ j, Summable (fun n => w n * tame j n)) ∧
      Summable (fun n => ‖decay n • coordinate n‖) ∧
      ‖extension‖ ≤ 2 ∧
      (∀ p : P, HasSum (fun n => (w n * p n) • atom n) (extension p) ∧
        extension p ∈ allowed) ∧
      (∀ N p, finite N p = ∑ n ∈ Finset.range N, (w n * p n) • atom n ∧
        finite N p ∈ allowed) ∧
      (∀ n, extension (lp.single 2 n 1) = w n • atom n ∧
        extension (lp.single 2 n (w n)⁻¹) = atom n) ∧
      (∀ N, ‖extension - finite N‖ ≤ 2 * decay N) ∧
      Filter.Tendsto finite Filter.atTop (𝓝 extension) ∧
      ∀ (k : ℕ) (detect : Y →L[ℝ] EuclideanSpace ℝ (Fin k)) (R : ℝ), 0 ≤ R →
        ∀ (N : ℕ) (p : P), ‖p‖ ≤ R →
          ‖detect (extension p) - detect (finite N p)‖ ≤ ‖detect‖ * R * (2 * decay N) := by
  intro Y _ _ _ allowed atom tame P coordinate decay hClosed hAtom hTame
  let denom : ℕ → ℝ := fun n => 1 + ‖atom n‖ + ∑ j ∈ Finset.range (n + 1), tame j n
  let scale : ℕ → ℝ := fun n => (denom n)⁻¹
  let w : ℕ → ℝ := fun n => decay n * scale n
  have hSumTameNN : ∀ n, 0 ≤ ∑ j ∈ Finset.range (n + 1), tame j n := fun n =>
    Finset.sum_nonneg fun j _ => hTame j n
  have hDenomGeOne : ∀ n, 1 ≤ denom n := fun n => by
    dsimp [denom]
    linarith [norm_nonneg (atom n), hSumTameNN n]
  have hDenomPos : ∀ n, 0 < denom n := fun n => lt_of_lt_of_le zero_lt_one (hDenomGeOne n)
  have hScalePos : ∀ n, 0 < scale n := fun n => inv_pos.mpr (hDenomPos n)
  have hScaleLeOne : ∀ n, scale n ≤ 1 := fun n => inv_le_one_of_one_le₀ (hDenomGeOne n)
  have hScaledNorm : ∀ n, ‖scale n • atom n‖ ≤ 1 := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (hScalePos n).le, inv_mul_eq_div]
    refine (div_le_one (hDenomPos n)).mpr ?_
    dsimp [denom]
    linarith [hSumTameNN n]
  have hDecayPos : ∀ n, 0 < decay n := fun n => pow_pos (by norm_num) n
  have hDecayNN : ∀ n, 0 ≤ decay n := fun n => (hDecayPos n).le
  have hDecaySum : Summable decay :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hDecayTsum : (∑' n, decay n) = 2 := by
    dsimp [decay]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hDecayTailTsum : ∀ N : ℕ, (∑' n, decay (N + n)) = 2 * decay N := by
    intro N
    have hPow : (fun n : ℕ => decay (N + n)) = fun n : ℕ => decay N * decay n := by
      funext n
      exact pow_add (1 / 2 : ℝ) N n
    rw [hPow, tsum_mul_left, hDecayTsum, mul_comm]
  have hTameBound : ∀ j n, j ≤ n → w n * tame j n ≤ decay n := by
    intro j n hjn
    have hjMem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)
    have hjLeSum : tame j n ≤ ∑ i ∈ Finset.range (n + 1), tame i n :=
      Finset.single_le_sum (fun i _ => hTame i n) hjMem
    have hjLeDenom : tame j n ≤ denom n := by
      dsimp [denom]
      linarith [norm_nonneg (atom n)]
    have hScaleTame : scale n * tame j n ≤ 1 := by
      dsimp [scale]
      rw [inv_mul_eq_div]
      exact (div_le_one (hDenomPos n)).mpr hjLeDenom
    calc
      w n * tame j n = decay n * (scale n * tame j n) := mul_assoc _ _ _
      _ ≤ decay n * 1 := mul_le_mul_of_nonneg_left hScaleTame (hDecayNN n)
      _ = decay n := mul_one _
  have hTameSummable : ∀ j, Summable (fun n => w n * tame j n) := by
    intro j
    rw [← summable_nat_add_iff j]
    have hTailDecay : Summable (fun n => decay (n + j)) :=
      (summable_nat_add_iff j).mpr hDecaySum
    exact Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (hDecayNN (n + j)) (hScalePos (n + j)).le)
        (hTame j (n + j)))
      (fun n => hTameBound j (n + j) (Nat.le_add_left j n))
      hTailDecay
  have hCoordNorm : ∀ n, ‖coordinate n‖ ≤ 1 := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound (coordinate n) zero_le_one fun p => ?_
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) p n
  let coeff : ℕ → P →L[ℝ] ℝ := fun n => decay n • coordinate n
  have hCoeffLeDecay : ∀ n, ‖coeff n‖ ≤ decay n := by
    intro n
    dsimp [coeff]
    rw [norm_smul, Real.norm_of_nonneg (hDecayNN n)]
    calc
      decay n * ‖coordinate n‖ ≤ decay n * 1 := mul_le_mul_of_nonneg_left (hCoordNorm n) (hDecayNN n)
      _ = decay n := mul_one _
  have hCoeffSum : Summable (fun n => ‖coeff n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hCoeffLeDecay hDecaySum
  have hCoeffTsumLe : (∑' n, ‖coeff n‖) ≤ 2 := by
    calc
      ∑' n, ‖coeff n‖ ≤ ∑' n, decay n := hCoeffSum.tsum_le_tsum hCoeffLeDecay hDecaySum
      _ = 2 := hDecayTsum
  have hCoeffTailLe : ∀ N : ℕ, (∑' n, ‖coeff (N + n)‖) ≤ 2 * decay N := by
    intro N
    have hCShift : Summable (fun n => ‖coeff (N + n)‖) :=
      hCoeffSum.comp_injective (add_right_injective N)
    have hDShift : Summable (fun n => decay (N + n)) :=
      hDecaySum.comp_injective (add_right_injective N)
    calc
      ∑' n, ‖coeff (N + n)‖ ≤ ∑' n, decay (N + n) :=
          hCShift.tsum_le_tsum (fun n => hCoeffLeDecay (N + n)) hDShift
      _ = 2 * decay N := hDecayTailTsum N
  let scaledAtom : ℕ → Y := fun n => scale n • atom n
  have hScaledAtom : ∀ n, scaledAtom n ∈ allowed ∧ ‖scaledAtom n‖ ≤ 1 := fun n =>
    ⟨allowed.smul_mem (scale n) (hAtom n), hScaledNorm n⟩
  obtain ⟨extension, finite, hExtNorm, hHasSumAllowed, hFiniteProp, hOpTail, hOpTendsto,
      _hDetSum, hDetTail⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsolutePerturbationsHaveUniformTails.absolute_relative_perturbations_converge_in_operator_norm_with_exact_detector_tails
      P Y allowed scaledAtom coeff 1 hClosed zero_le_one hScaledAtom hCoeffSum
  have hTermEq : ∀ (p : P) (n : ℕ), coeff n p • scaledAtom n = (w n * p n) • atom n := by
    intro p n
    change (decay n * p n) • (scale n • atom n) = (decay n * scale n * p n) • atom n
    rw [smul_smul]
    congr 1
    ring
  have hHasSumW : ∀ p : P, HasSum (fun n => (w n * p n) • atom n) (extension p) := by
    intro p
    have hEq : (fun n => (w n * p n) • atom n) = fun n => coeff n p • scaledAtom n :=
      funext fun n => (hTermEq p n).symm
    rw [hEq]
    exact (hHasSumAllowed p).1
  have hFiniteW : ∀ (N : ℕ) (p : P),
      finite N p = ∑ n ∈ Finset.range N, (w n * p n) • atom n := by
    intro N p
    rw [(hFiniteProp N p).1]
    exact Finset.sum_congr rfl fun n _ => hTermEq p n
  have hSingleEval : ∀ (n : ℕ) (c : ℝ), extension (lp.single 2 n c) = (w n * c) • atom n := by
    intro n c
    let q : P := lp.single 2 n c
    have h1 : HasSum (fun m => (w m * q m) • atom m) (extension q) := hHasSumW q
    have h2 : HasSum (fun m => (w m * q m) • atom m) ((w n * c) • atom n) := by
      have hSingle : HasSum (fun m => (w m * q m) • atom m) ((w n * q n) • atom n) := by
        refine hasSum_single n fun m hm => ?_
        have hqm : q m = 0 := by
          change (lp.single (E := fun _ : ℕ => ℝ) 2 n c) m = 0
          rw [lp.single_apply, Pi.single_eq_of_ne hm]
        rw [hqm, mul_zero, zero_smul]
      have hqn : q n = c := by
        change (lp.single (E := fun _ : ℕ => ℝ) 2 n c) n = c
        rw [lp.single_apply, Pi.single_eq_same]
      rwa [hqn] at hSingle
    exact h1.unique h2
  have hWNeZero : ∀ n, w n ≠ 0 := fun n => (mul_pos (hDecayPos n) (hScalePos n)).ne'
  refine ⟨scale, extension, finite,
    fun n => ⟨hScalePos n, hScaleLeOne n, hScaledNorm n⟩,
    hTameBound, hTameSummable, hCoeffSum, ?_,
    fun p => ⟨hHasSumW p, (hHasSumAllowed p).2⟩,
    fun N p => ⟨hFiniteW N p, (hFiniteProp N p).2⟩,
    fun n => ⟨by simpa [mul_one] using hSingleEval n 1,
      by rw [hSingleEval n (w n)⁻¹, mul_inv_cancel₀ (hWNeZero n), one_smul]⟩,
    fun N => ?_, hOpTendsto, ?_⟩
  · calc
      ‖extension‖ ≤ 1 * (∑' n, ‖coeff n‖) := hExtNorm
      _ = ∑' n, ‖coeff n‖ := one_mul _
      _ ≤ 2 := hCoeffTsumLe
  · calc
      ‖extension - finite N‖ ≤ 1 * (∑' n, ‖coeff (N + n)‖) := hOpTail N
      _ = ∑' n, ‖coeff (N + n)‖ := one_mul _
      _ ≤ 2 * decay N := hCoeffTailLe N
  · intro k detect R hR N p hp
    calc
      ‖detect (extension p) - detect (finite N p)‖
          ≤ ‖detect‖ * R * (1 * (∑' n, ‖coeff (N + n)‖)) := hDetTail k detect N R hR p hp
      _ = ‖detect‖ * R * (∑' n, ‖coeff (N + n)‖) := by rw [one_mul]
      _ ≤ ‖detect‖ * R * (2 * decay N) :=
          mul_le_mul_of_nonneg_left (hCoeffTailLe N) (mul_nonneg (norm_nonneg detect) hR)

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights
