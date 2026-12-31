import KnotHolonomy.ProofExecution20261113.OriginalTheOneCenterQuaternionLimitIsClassicallyParallelOnTheWindow
import KnotHolonomy.ProofExecution20261113.OriginalOneCenterControlsEveryAlmostParallelQuaternionOnTheSameConvexWindow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Set
open scoped _root_.Topology ContDiff
local notation "Q" => Quaternion ℝ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
open KnotHolonomy.ProofExecution20261113.OriginalOneCenterControlsEveryAlmostParallelQuaternionOnTheSameConvexWindow
open KnotHolonomy.ProofExecution20261113.OriginalTheOneCenterQuaternionLimitIsClassicallyParallelOnTheWindow
open private derivative_error from
  KnotHolonomy.ProofExecution20261113.OriginalTheOneCenterQuaternionLimitIsClassicallyParallelOnTheWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryBoundedParallelQuaternionHasOneNormOnTheEntireConvexChart

/- Compare the parallel limit with the zero section of the same connection.
   Both residuals vanish, so the oscillation estimate is exact. -/
private theorem norm_from_center
    (U : Set E4) (hcv : Convex ℝ U) (ho : IsOpen U)
    (c : E4) (hc : c ∈ U) (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ U, ‖x - c‖ ≤ D)
    (B : Fin 4 → E4 → Q) (hskew : ∀ i x, x ∈ U → (B i x).re = 0)
    (S : E4 → Q) (hreg : ContDiffOn ℝ 1 S U)
    (hbound : ∀ x ∈ U, ‖S x‖ ≤ 3)
    (hp : ∀ i : Fin 4, ∀ x ∈ U, fderiv ℝ S x (EuclideanSpace.single i (1 : ℝ)) +
      B i x * S x - S x * B i x = 0) :
    ∀ x ∈ U, ‖S x‖ = ‖S c‖ := by
  have hpair := oneCenterEstimate U hcv c hc D hD hdiam B hskew
    S (fun _ => 0) 0 0 le_rfl le_rfl (by
      intro x hx
      refine ⟨hreg.differentiableOn_one.differentiableAt (ho.mem_nhds hx),
        differentiableAt_const _, hbound x hx, ?_, ?_⟩
      · norm_num
      · intro i
        constructor
        · change ‖fderiv ℝ S x (EuclideanSpace.single i (1 : ℝ)) +
            B i x * S x - S x * B i x‖ ≤ 0
          simp only [hp i x hx, norm_zero, le_refl]
        · change ‖fderiv ℝ (fun _ : E4 => (0 : Q)) x (EuclideanSpace.single i (1 : ℝ)) +
            B i x * 0 - 0 * B i x‖ ≤ 0
          simp)
  intro x hx
  have hzero : |‖S x‖ ^ 2 - ‖S c‖ ^ 2| ≤ 0 := by
    simpa only [sub_zero, add_zero, mul_zero, zero_mul] using hpair.2.2 x hx
  have hsq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem parallel_limit_with_constant_norm_and_derivative_bound :
    ∀ U : Set E4, Convex ℝ U → IsOpen U → ∀ c : E4, c ∈ U →
    ∀ D : ℝ, 0 ≤ D → (∀ x ∈ U, ‖x - c‖ ≤ D) →
    ∀ B : Fin 4 → E4 → Q, (∀ i x, x ∈ U → (B i x).re = 0) →
    ∀ L : ℝ, 0 ≤ L → (∀ i, ContinuousOn (B i) U) → (∀ i x, x ∈ U → ‖B i x‖ ≤ L) →
    let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
    let R := fun i f x => d i f x + B i x * f x - f x * B i x
    ∀ (F : ℕ → E4 → Q) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → Tendsto a atTop (𝓝 0) →
    (∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x ∧ ‖F n x‖ ≤ 3 ∧
      ∀ i, ‖R i (F n) x‖ ≤ a n) → CauchySeq (fun n => F n c) →
    ∃ S : E4 → Q, ContinuousOn S U ∧ TendstoUniformlyOn F S atTop U ∧
      (∀ x ∈ U, ‖S x‖ ≤ 3) ∧
      (∀ n x, x ∈ U → ‖F n x - S x‖ ^ 2 ≤ ‖F n c - S c‖ ^ 2 + 48 * a n * D) ∧
      ContDiffOn ℝ 1 S U ∧ (∀ i x, x ∈ U → R i S x = 0) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ S) atTop U ∧
      (∀ x ∈ U, ‖S x‖ = ‖S c‖) ∧
      (∀ n x, x ∈ U → ‖fderiv ℝ (F n) x - fderiv ℝ S x‖ ≤
        4 * (a n + 2 * L * ‖F n x - S x‖)) := by
  intro U hcv ho c hc D hD hdiam B hskew L hL hcont hb d R F a ha ha0 hf hC
  obtain ⟨S, hS, hFS, hbound, hcenter, hreg, hp, hu⟩ :=
    parallel_limit_on_open_window U hcv ho c hc D hD hdiam B hskew L hL
      hcont hb F a ha ha0 hf hC
  have hnorm := norm_from_center U hcv ho c hc D hD hdiam B hskew S hreg hbound hp
  refine ⟨S, hS, hFS, hbound, hcenter, hreg, hp, hu, hnorm, ?_⟩
  intro n x hx
  exact derivative_error B (F n) S x (fderiv ℝ S x) (a n) L (ha n) hL
    (fun i => hb i x hx) (hf n x hx).2.2 (fun i => hp i x hx)

private theorem checkedExpected :
  ∀ U : Set E4, Convex ℝ U → IsOpen U → ∀ c : E4, c ∈ U →
    ∀ D : ℝ, 0 ≤ D → (∀ x ∈ U, ‖x - c‖ ≤ D) →
    ∀ B : Fin 4 → E4 → Q, (∀ i x, x ∈ U → (B i x).re = 0) →
    ∀ L : ℝ, 0 ≤ L → (∀ i, ContinuousOn (B i) U) → (∀ i x, x ∈ U → ‖B i x‖ ≤ L) →
    let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
    let R := fun i f x => d i f x + B i x * f x - f x * B i x
    ∀ (F : ℕ → E4 → Q) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → Tendsto a atTop (𝓝 0) →
    (∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x ∧ ‖F n x‖ ≤ 3 ∧
      ∀ i, ‖R i (F n) x‖ ≤ a n) → CauchySeq (fun n => F n c) →
    ∃ S : E4 → Q, ContinuousOn S U ∧ TendstoUniformlyOn F S atTop U ∧
      (∀ x ∈ U, ‖S x‖ ≤ 3) ∧
      (∀ n x, x ∈ U → ‖F n x - S x‖ ^ 2 ≤ ‖F n c - S c‖ ^ 2 + 48 * a n * D) ∧
      ContDiffOn ℝ 1 S U ∧ (∀ i x, x ∈ U → R i S x = 0) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ S) atTop U ∧
      (∀ x ∈ U, ‖S x‖ = ‖S c‖) ∧
      (∀ n x, x ∈ U → ‖fderiv ℝ (F n) x - fderiv ℝ S x‖ ≤
        4 * (a n + 2 * L * ‖F n x - S x‖)) := parallel_limit_with_constant_norm_and_derivative_bound

end KnotHolonomy.ProofExecution20261113.OriginalEveryBoundedParallelQuaternionHasOneNormOnTheEntireConvexChart
