import KnotHolonomy.ProofExecution20261113.OriginalOneCenterControlsEveryAlmostParallelQuaternionOnTheSameConvexWindow
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 50000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ
open OriginalOneCenterControlsEveryAlmostParallelQuaternionOnTheSameConvexWindow (oneCenterEstimate)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCauchyCenterGivesUniformConvergenceOnTheFullPhysicalWindow

/- All tails are chosen at the center. The estimate still works for
   D = 0 because the residual is multiplied by D before choosing a tail. -/
private theorem cauchy_on_window
    (F : ℕ → E4 → Q) (a : ℕ → ℝ) (D : ℝ) (c x : E4)
    (ha : Tendsto a atTop (𝓝 0))
    (hc : CauchySeq (fun n => F n c))
    (hp : ∀ n m, ‖F n x - F m x‖ ^ 2 ≤
      ‖F n c - F m c‖ ^ 2 + 48 * (a n + a m) * D) :
    CauchySeq (fun n => F n x) := by
  have ht : Tendsto (fun n => 48 * a n * D) atTop (𝓝 0) := by
    simpa using (ha.const_mul 48).mul_const D
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / 2) (half_pos hε)
  have ht' : ∀ᶠ n in atTop, 48 * a n * D < ε ^ 2 / 4 :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.1 ht'
  refine ⟨max N K, ?_⟩
  intro n hn m hm
  have hnm : dist (F n c) (F m c) < ε / 2 :=
    hN n (le_of_max_le_left hn) m (le_of_max_le_left hm)
  rw [dist_eq_norm] at hnm
  have hc2 := (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).2 hnm
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).1
  refine (hp n m).trans_lt ?_
  linarith only [hc2, hK n (le_of_max_le_right hn),
    hK m (le_of_max_le_right hm), sq_pos_of_pos hε]

private theorem limit_comparison
    (F : ℕ → E4 → Q) (S : E4 → Q) (a : ℕ → ℝ)
    (D : ℝ) (c x : E4) (n : ℕ)
    (ha : Tendsto a atTop (𝓝 0))
    (hc : Tendsto (fun m => F m c) atTop (𝓝 (S c)))
    (hx : Tendsto (fun m => F m x) atTop (𝓝 (S x)))
    (hp : ∀ m, ‖F n x - F m x‖ ^ 2 ≤
      ‖F n c - F m c‖ ^ 2 + 48 * (a n + a m) * D) :
    ‖F n x - S x‖ ^ 2 ≤ ‖F n c - S c‖ ^ 2 + 48 * a n * D := by
  have hl : Tendsto (fun m => ‖F n x - F m x‖ ^ 2) atTop
      (𝓝 (‖F n x - S x‖ ^ 2)) :=
    (tendsto_const_nhds.sub hx).norm.pow 2
  have hr : Tendsto (fun m => ‖F n c - F m c‖ ^ 2) atTop
      (𝓝 (‖F n c - S c‖ ^ 2)) :=
    (tendsto_const_nhds.sub hc).norm.pow 2
  have he : Tendsto (fun m => 48 * (a n + a m) * D) atTop
      (𝓝 (48 * a n * D)) := by
    simpa using ((ha.const_add (a n)).const_mul 48).mul_const D
  exact le_of_tendsto_of_tendsto hl (hr.add he) (Eventually.of_forall hp)

private theorem uniform_of_comparison
    (U : Set E4) (F : ℕ → E4 → Q) (S : E4 → Q) (a : ℕ → ℝ)
    (D : ℝ) (c : E4)
    (ha : Tendsto a atTop (𝓝 0))
    (hc : Tendsto (fun n => F n c) atTop (𝓝 (S c)))
    (hp : ∀ n x, x ∈ U →
      ‖F n x - S x‖ ^ 2 ≤ ‖F n c - S c‖ ^ 2 + 48 * a n * D) :
    TendstoUniformlyOn F S atTop U := by
  have ht : Tendsto (fun n => ‖F n c - S c‖ ^ 2 + 48 * a n * D)
      atTop (𝓝 0) := by
    simpa using ((hc.sub_const (S c)).norm.pow 2).add
      ((ha.const_mul 48).mul_const D)
  refine Metric.tendstoUniformlyOn_iff.2 ?_
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ((hp n x hx).trans_lt hn)

theorem uniformLimitFromCenter :
∀ (U : Set E4), Convex ℝ U → ∀ c ∈ U, ∀ D : ℝ, 0 ≤ D →
  (∀ x ∈ U, ‖x - c‖ ≤ D) → ∀ B : Fin 4 → E4 → Q,
  (∀ i x, x ∈ U → (B i x).re = 0) →
  let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
  let R := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    d i f x + B i x * f x - f x * B i x
  ∀ (F : ℕ → E4 → Q) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → Tendsto a atTop (𝓝 0) →
    (∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x ∧ ‖F n x‖ ≤ 3 ∧
      ∀ i, ‖R i (F n) x‖ ≤ a n) → CauchySeq (fun n => F n c) →
    ∃ S : E4 → Q, ContinuousOn S U ∧ TendstoUniformlyOn F S atTop U ∧
      (∀ x ∈ U, ‖S x‖ ≤ 3) ∧
      (∀ n x, x ∈ U → ‖F n x - S x‖ ^ 2 ≤ ‖F n c - S c‖ ^ 2 + 48 * a n * D) := by
  intro U hU c hc D hD hrad B hB d R F a ha hat hF hC
  have hp : ∀ n m x, x ∈ U → ‖F n x - F m x‖ ^ 2 ≤
      ‖F n c - F m c‖ ^ 2 + 48 * (a n + a m) * D := by
    intro n m x hx
    have hall := oneCenterEstimate U hU c hc D hD hrad B hB
      (F n) (F m) (a n) (a m) (ha n) (ha m) (by
        intro z hz
        obtain ⟨hdn, hbn, hrn⟩ := hF n z hz
        obtain ⟨hdm, hbm, hrm⟩ := hF m z hz
        exact ⟨hdn, hdm, hbn, hbm, fun i => ⟨hrn i, hrm i⟩⟩)
    have h := (abs_le.mp (hall.2.2 x hx)).2
    linarith only [h]
  have hex : ∀ x : E4, ∃ q : Q, x ∈ U →
      Tendsto (fun n => F n x) atTop (𝓝 q) := by
    intro x
    by_cases hx : x ∈ U
    · have hs := cauchy_on_window F a D c x hat hC (fun n m => hp n m x hx)
      obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hs
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose S hS using hex
  have hlim : ∀ n x, x ∈ U →
      ‖F n x - S x‖ ^ 2 ≤ ‖F n c - S c‖ ^ 2 + 48 * a n * D := by
    intro n x hx
    exact limit_comparison F S a D c x n hat (hS c hc) (hS x hx)
      (fun m => hp n m x hx)
  have hu := uniform_of_comparison U F S a D c hat (hS c hc) hlim
  refine ⟨S, hu.continuousOn ?_, hu, ?_, hlim⟩
  · exact (Eventually.of_forall (fun n x hx =>
      (hF n x hx).1.continuousAt.continuousWithinAt)).frequently
  · intro x hx
    exact le_of_tendsto (hS x hx).norm
      (Eventually.of_forall fun n => (hF n x hx).2.1)

private theorem checkedExpected :
  ∀ (U : Set E4), Convex ℝ U → ∀ c ∈ U, ∀ D : ℝ, 0 ≤ D →
  (∀ x ∈ U, ‖x - c‖ ≤ D) → ∀ B : Fin 4 → E4 → Q,
  (∀ i x, x ∈ U → (B i x).re = 0) →
  let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
  let R := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    d i f x + B i x * f x - f x * B i x
  ∀ (F : ℕ → E4 → Q) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → Tendsto a atTop (𝓝 0) →
    (∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x ∧ ‖F n x‖ ≤ 3 ∧
      ∀ i, ‖R i (F n) x‖ ≤ a n) → CauchySeq (fun n => F n c) →
    ∃ S : E4 → Q, ContinuousOn S U ∧ TendstoUniformlyOn F S atTop U ∧
      (∀ x ∈ U, ‖S x‖ ≤ 3) ∧
      (∀ n x, x ∈ U → ‖F n x - S x‖ ^ 2 ≤ ‖F n c - S c‖ ^ 2 + 48 * a n * D) := uniformLimitFromCenter

end KnotHolonomy.ProofExecution20261113.OriginalOneCauchyCenterGivesUniformConvergenceOnTheFullPhysicalWindow
