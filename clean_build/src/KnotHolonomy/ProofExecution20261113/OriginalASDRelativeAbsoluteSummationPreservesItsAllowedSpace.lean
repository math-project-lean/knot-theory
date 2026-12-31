import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeFiniteHolonomyDetectorSelection

noncomputable section
open Set Filter Function
open scoped _root_.Topology BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsoluteSummationPreservesItsAllowedSpace
universe u v

/-- Absolute-summable relative parameter combinations of a uniformly bounded countable atom family
in a closed allowed subspace define continuous linear finite-prefix and full extension maps,
preserve the allowed subspace, satisfy the exact tail norm estimate, and commute with every
finite-dimensional continuous linear detector. -/
theorem absolute_relative_parameter_summation_has_its_finite_and_detected_values :
∀ (P : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (allowed : Submodule ℝ Y)
    (atom : ℕ → Y) (coeff : ℕ → P →L[ℝ] ℝ) (B C : ℝ),
  IsClosed (allowed : Set Y) → 0 ≤ B → 0 ≤ C →
  (∀ n, atom n ∈ allowed ∧ ‖atom n‖ ≤ B) →
  (∀ p : P, Summable (fun n => |coeff n p|) ∧ (∑' n, |coeff n p|) ≤ C * ‖p‖) →
  ∃ (extension : P →L[ℝ] Y) (finite : ℕ → P →L[ℝ] Y),
    ‖extension‖ ≤ B * C ∧
    (∀ p : P,
      HasSum (fun n => coeff n p • atom n) (extension p) ∧ extension p ∈ allowed) ∧
    (∀ (N : ℕ) (p : P),
      finite N p = ∑ n ∈ Finset.range N, coeff n p • atom n ∧
      finite N p ∈ allowed ∧
      ‖extension p - finite N p‖ ≤ B * (∑' n, |coeff (N + n) p|)) ∧
    (∀ p : P, Tendsto (fun N => finite N p) atTop (𝓝 (extension p))) ∧
    (∀ (k : ℕ) (detect : Y →L[ℝ] EuclideanSpace ℝ (Fin k)) (p : P),
      HasSum (fun n => coeff n p • detect (atom n)) (detect (extension p)) ∧
      Tendsto (fun N => detect (finite N p)) atTop (𝓝 (detect (extension p)))) := by
  intro P _ _ Y _ _ _ allowed atom coeff B C hClosed hB hC hAtom hCoeff
  have hTermNorm : ∀ (p : P) (n : ℕ), ‖coeff n p • atom n‖ ≤ B * |coeff n p| := by
    intro p n
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hAtom n).2 (abs_nonneg _)
  have hBSummable : ∀ p : P, Summable (fun n => B * |coeff n p|) := fun p =>
    (hCoeff p).1.mul_left B
  have hNormSummable : ∀ p : P, Summable (fun n => ‖coeff n p • atom n‖) := fun p =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hTermNorm p) (hBSummable p)
  have hSummable : ∀ p : P, Summable (fun n => coeff n p • atom n) := fun p =>
    (hNormSummable p).of_norm
  let extLin : P →ₗ[ℝ] Y :=
    { toFun := fun p => ∑' n, coeff n p • atom n
      map_add' := fun p q => by
        have hEq : (fun n => coeff n (p + q) • atom n) =
            fun n => coeff n p • atom n + coeff n q • atom n := by
          funext n
          rw [map_add, add_smul]
        rw [hEq]
        exact ((hSummable p).hasSum.add (hSummable q).hasSum).tsum_eq
      map_smul' := fun r p => by
        have hEq : (fun n => coeff n (r • p) • atom n) =
            fun n => r • (coeff n p • atom n) := by
          funext n
          rw [map_smul, smul_eq_mul, mul_smul]
        change (∑' n, coeff n (r • p) • atom n) = r • ∑' n, coeff n p • atom n
        rw [hEq]
        exact ((hSummable p).hasSum.const_smul r).tsum_eq }
  have hBound : ∀ p : P, ‖extLin p‖ ≤ (B * C) * ‖p‖ := by
    intro p
    calc
      ‖∑' n, coeff n p • atom n‖
          ≤ ∑' n, ‖coeff n p • atom n‖ := norm_tsum_le_tsum_norm (hNormSummable p)
      _ ≤ ∑' n, B * |coeff n p| :=
          (hNormSummable p).tsum_le_tsum (hTermNorm p) (hBSummable p)
      _ = B * ∑' n, |coeff n p| := tsum_mul_left
      _ ≤ B * (C * ‖p‖) := mul_le_mul_of_nonneg_left (hCoeff p).2 hB
      _ = (B * C) * ‖p‖ := (mul_assoc B C ‖p‖).symm
  let extension : P →L[ℝ] Y := extLin.mkContinuous (B * C) hBound
  let finite : ℕ → P →L[ℝ] Y := fun N =>
    ∑ n ∈ Finset.range N, (coeff n).smulRight (atom n)
  have hExtNorm : ‖extension‖ ≤ B * C :=
    LinearMap.mkContinuous_norm_le extLin (mul_nonneg hB hC) hBound
  have hFinApply : ∀ (N : ℕ) (p : P),
      finite N p = ∑ n ∈ Finset.range N, coeff n p • atom n := by
    intro N p
    simp [finite]
  have hFinMem : ∀ (N : ℕ) (p : P), finite N p ∈ allowed := by
    intro N p
    rw [hFinApply N p]
    exact Submodule.sum_mem allowed fun n _ => allowed.smul_mem (coeff n p) (hAtom n).1
  have hHasSum : ∀ p : P, HasSum (fun n => coeff n p • atom n) (extension p) := fun p =>
    (hSummable p).hasSum
  have hTendsto : ∀ p : P, Tendsto (fun N => finite N p) atTop (𝓝 (extension p)) := by
    intro p
    have hEq : (fun N => finite N p) = fun N => ∑ n ∈ Finset.range N, coeff n p • atom n :=
      funext fun N => hFinApply N p
    rw [hEq]
    exact (hHasSum p).tendsto_sum_nat
  have hExtMem : ∀ p : P, extension p ∈ allowed := fun p =>
    hClosed.mem_of_tendsto (hTendsto p) (Eventually.of_forall fun N => hFinMem N p)
  have hTailBound : ∀ (N : ℕ) (p : P),
      ‖extension p - finite N p‖ ≤ B * (∑' n, |coeff (N + n) p|) := by
    intro N p
    have hSplit :
        (∑ n ∈ Finset.range N, coeff n p • atom n) +
          (∑' n, coeff (n + N) p • atom (n + N)) = extension p :=
      (hSummable p).sum_add_tsum_nat_add N
    have hSub : extension p - finite N p = ∑' n, coeff (N + n) p • atom (N + n) := by
      rw [hFinApply N p]
      have hSub' : extension p - ∑ n ∈ Finset.range N, coeff n p • atom n =
          ∑' n, coeff (n + N) p • atom (n + N) :=
        (eq_sub_of_add_eq' hSplit).symm
      rw [hSub']
      exact tsum_congr fun n => by rw [Nat.add_comm]
    have hNormTail : Summable (fun n => ‖coeff (N + n) p • atom (N + n)‖) :=
      (hNormSummable p).comp_injective (add_right_injective N)
    have hBTail : Summable (fun n => B * |coeff (N + n) p|) :=
      ((hCoeff p).1.comp_injective (add_right_injective N)).mul_left B
    rw [hSub]
    calc
      ‖∑' n, coeff (N + n) p • atom (N + n)‖
          ≤ ∑' n, ‖coeff (N + n) p • atom (N + n)‖ := norm_tsum_le_tsum_norm hNormTail
      _ ≤ ∑' n, B * |coeff (N + n) p| :=
          hNormTail.tsum_le_tsum (fun n => hTermNorm p (N + n)) hBTail
      _ = B * ∑' n, |coeff (N + n) p| := tsum_mul_left
  refine ⟨extension, finite, hExtNorm, fun p => ⟨hHasSum p, hExtMem p⟩,
    fun N p => ⟨hFinApply N p, hFinMem N p, hTailBound N p⟩, hTendsto, ?_⟩
  intro k detect p
  refine ⟨?_, (detect.continuous.tendsto (extension p)).comp (hTendsto p)⟩
  have hDetSum : HasSum (fun n => detect (coeff n p • atom n)) (detect (extension p)) :=
    (hHasSum p).map detect.toLinearMap.toAddMonoidHom detect.continuous
  have hEq : (fun n => coeff n p • detect (atom n)) = fun n => detect (coeff n p • atom n) := by
    funext n
    exact (map_smul detect (coeff n p) (atom n)).symm
  rw [hEq]
  exact hDetSum

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsoluteSummationPreservesItsAllowedSpace
