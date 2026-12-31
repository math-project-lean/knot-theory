import KnotHolonomy.ProofExecution20261113.OriginalOneCauchyCenterGivesUniformConvergenceOnTheFullPhysicalWindow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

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
open KnotHolonomy.ProofExecution20261113.OriginalOneCauchyCenterGivesUniformConvergenceOnTheFullPhysicalWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneCenterQuaternionLimitIsClassicallyParallelOnTheWindow

/- The derivative is constructed from its four physical columns. In particular,
   no differentiability of the connection is needed to obtain a continuous
   candidate for the limit of the derivatives. -/
private def column (B : Fin 4 → E4 → Q) (S : E4 → Q) (i : Fin 4) (x : E4) : Q :=
  -(B i x * S x) + S x * B i x

private def assemble (v : Fin 4 → Q) : E4 →L[ℝ] Q :=
  ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (v i)

private def candidate (B : Fin 4 → E4 → Q) (S : E4 → Q) (x : E4) : E4 →L[ℝ] Q :=
  assemble (fun i => column B S i x)

private theorem assemble_apply (v : Fin 4 → Q) (y : E4) :
    assemble v y = ∑ i : Fin 4, y i • v i := by
  unfold assemble
  rw [_root_.sum_apply]
  rfl

private theorem assemble_single (v : Fin 4 → Q) (j : Fin 4) :
    assemble v (EuclideanSpace.single j (1 : ℝ)) = v j := by
  rw [assemble_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

private theorem candidate_parallel (B : Fin 4 → E4 → Q) (S : E4 → Q)
    (x : E4) (i : Fin 4) :
    candidate B S x (EuclideanSpace.single i (1 : ℝ)) +
      B i x * S x - S x * B i x = 0 := by
  unfold candidate
  rw [assemble_single]
  unfold column
  abel

private theorem continuous_column {U : Set E4} {B : Fin 4 → E4 → Q} {S : E4 → Q}
    (hB : ∀ i, ContinuousOn (B i) U) (hS : ContinuousOn S U) (i : Fin 4) :
    ContinuousOn (column B S i) U :=
  ((hB i).mul hS).neg.add (hS.mul (hB i))

private theorem continuous_candidate {U : Set E4} {B : Fin 4 → E4 → Q} {S : E4 → Q}
    (hB : ∀ i, ContinuousOn (B i) U) (hS : ContinuousOn S U) :
    ContinuousOn (candidate B S) U := by
  change ContinuousOn (fun x => ∑ i : Fin 4,
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (column B S i x)) U
  apply continuousOn_finsetSum
  intro i _
  let T : Q →L[ℝ] E4 →L[ℝ] Q :=
    ContinuousLinearMap.smulRightL ℝ E4 Q (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact T.continuous.comp_continuousOn (continuous_column hB hS i)

/- Work with an arbitrary operator satisfying the column equations.
   This permits the same estimate to be used before identifying the
   limit derivative and afterwards with the actual fderiv. -/
private theorem column_error (b v w p q : Q) (a L : ℝ)
    (hb : ‖b‖ ≤ L) (hp : ‖p + b * v - v * b‖ ≤ a)
    (hq : q + b * w - w * b = 0) :
    ‖p - q‖ ≤ a + 2 * L * ‖v - w‖ := by
  have hid : p - q =
      (p + b * v - v * b) - b * (v - w) + (v - w) * b := by
    calc
      p - q = p - q + (q + b * w - w * b) := by rw [hq, add_zero]
      _ = _ := by rw [mul_sub, sub_mul]; abel
  have hleft : ‖b * (v - w)‖ ≤ L * ‖v - w‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hright : ‖(v - w) * b‖ ≤ L * ‖v - w‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  rw [hid]
  calc
    _ ≤ ‖p + b * v - v * b - b * (v - w)‖ + ‖(v - w) * b‖ :=
      norm_add_le _ _
    _ ≤ (‖p + b * v - v * b‖ + ‖b * (v - w)‖) + ‖(v - w) * b‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (a + L * ‖v - w‖) + L * ‖v - w‖ :=
      add_le_add (add_le_add hp hleft) hright
    _ = _ := by ring

private theorem expand_operator (T : E4 →L[ℝ] Q) (y : E4) :
    T y = ∑ i : Fin 4, y i • T (EuclideanSpace.single i (1 : ℝ)) := by
  have h := congrArg T ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y)
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h.symm

private theorem four_columns_bound (T : E4 →L[ℝ] Q) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i : Fin 4, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ≤ r) :
    ‖T‖ ≤ 4 * r := by
  refine T.opNorm_le_bound (by positivity) ?_
  intro y
  rw [expand_operator T y]
  calc
    _ ≤ ∑ i : Fin 4, ‖y i • T (EuclideanSpace.single i (1 : ℝ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖y‖ * r := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le y i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * r * ‖y‖ := by simp; ring

private theorem derivative_error (B : Fin 4 → E4 → Q)
    (F S : E4 → Q) (x : E4) (T : E4 →L[ℝ] Q)
    (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hb : ∀ i, ‖B i x‖ ≤ L)
    (hf : ∀ i : Fin 4, ‖fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) +
      B i x * F x - F x * B i x‖ ≤ a)
    (ht : ∀ i : Fin 4, T (EuclideanSpace.single i (1 : ℝ)) +
      B i x * S x - S x * B i x = 0) :
    ‖fderiv ℝ F x - T‖ ≤ 4 * (a + 2 * L * ‖F x - S x‖) := by
  apply four_columns_bound _ _ (by positivity)
  intro i
  rw [_root_.sub_apply]
  exact column_error (B i x) (F x) (S x) _ _ a L (hb i) (hf i) (ht i)

/- The two errors can be made small with one tolerance. This formulation
   also covers the case of the zero connection, without dividing by L. -/
private theorem choose_tolerance (L ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 4 * (δ + 2 * L * δ) < ε := by
  have h : Continuous (fun t : ℝ => 4 * (t + 2 * L * t)) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => 4 * (t + 2 * L * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ))).tendsto
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 4 * (t + 2 * L * t) < ε :=
    h0.eventually (gt_mem_nhds hε)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and he).exists

private theorem uniform_of_norm_error {X : Type} [SeminormedAddCommGroup X]
    {U : Set E4} {T : ℕ → E4 → X} {A : E4 → X}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ U, ‖T n x - A x‖ < ε) :
    TendstoUniformlyOn T A atTop U := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [h ε hε] with n hn
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact hn x hx

private theorem uniform_derivatives
    {U : Set E4} {B : Fin 4 → E4 → Q} {L : ℝ}
    (hL : 0 ≤ L) (hb : ∀ i x, x ∈ U → ‖B i x‖ ≤ L)
    {F : ℕ → E4 → Q} {S : E4 → Q} {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hFS : TendstoUniformlyOn F S atTop U)
    (hr : ∀ n x, x ∈ U → ∀ i : Fin 4,
      ‖fderiv ℝ (F n) x (EuclideanSpace.single i (1 : ℝ)) +
        B i x * F n x - F n x * B i x‖ ≤ a n) :
    TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (candidate B S) atTop U := by
  refine uniform_of_norm_error (T := fun n => fderiv ℝ (F n))
    (A := candidate B S) (U := U) ?_
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := choose_tolerance L ε hε
  have hs := Metric.tendstoUniformlyOn_iff.mp hFS δ hδ
  have hsmall : ∀ᶠ n in atTop, a n < δ := ha0.eventually (gt_mem_nhds hδ)
  filter_upwards [hs, hsmall] with n hn han
  intro x hx
  have hnorm : ‖F n x - S x‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hn x hx).le
  calc
    _ ≤ 4 * (a n + 2 * L * ‖F n x - S x‖) :=
      derivative_error B (F n) S x (candidate B S x) (a n) L (ha n) hL
        (fun i => hb i x hx) (hr n x hx) (candidate_parallel B S x)
    _ ≤ 4 * (δ + 2 * L * δ) :=
      mul_le_mul_of_nonneg_left
        (add_le_add han.le (mul_le_mul_of_nonneg_left hnorm (by positivity)))
        (by norm_num)
    _ < ε := he

private theorem identify_limit
    {U : Set E4} (ho : IsOpen U) {F : ℕ → E4 → Q} {S : E4 → Q}
    {A : E4 → E4 →L[ℝ] Q}
    (hf : ∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x)
    (hs : TendstoUniformlyOn F S atTop U)
    (hd : TendstoUniformlyOn (fun n => fderiv ℝ (F n)) A atTop U) :
    ∀ x ∈ U, HasFDerivAt S (A x) x := by
  have hder : ∀ n x, x ∈ U → HasFDerivAt (F n) (fderiv ℝ (F n) x) x :=
    fun n x hx => (hf n x hx).hasFDerivAt
  have hpoint : ∀ x ∈ U, Tendsto (fun n => F n x) atTop (𝓝 (S x)) :=
    fun _ hx => hs.tendsto_at hx
  intro x hx
  exact hasFDerivAt_of_tendstoUniformlyOn ho hd hder hpoint hx

private theorem regularity
    {U : Set E4} (ho : IsOpen U) {S : E4 → Q} {A : E4 → E4 →L[ℝ] Q}
    (hc : ContinuousOn A U) (hd : ∀ x ∈ U, HasFDerivAt S (A x) x) :
    ContDiffOn ℝ 1 S U ∧ EqOn (fderiv ℝ S) A U := by
  have heq : EqOn (fderiv ℝ S) A U := fun _ hx => (hd _ hx).fderiv
  refine ⟨?_, heq⟩
  change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) S U
  rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨?_, ?_, contDiffOn_zero.mpr (hc.congr heq)⟩
  · intro x hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro h
    simp at h

theorem parallel_limit_on_open_window :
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
      TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ S) atTop U := by
  intro U hcv ho c hc D hD hdiam B hskew L hL hcont hb d R F a ha ha0 hf hC
  obtain ⟨S, hS, hFS, hbound, hcenter⟩ :=
    uniformLimitFromCenter U hcv c hc D hD hdiam B hskew F a ha ha0 hf hC
  have hr : ∀ n x, x ∈ U → ∀ i, ‖R i (F n) x‖ ≤ a n :=
    fun n x hx => (hf n x hx).2.2
  have hdiff : ∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x :=
    fun n x hx => (hf n x hx).1
  have hu := uniform_derivatives hL hb ha ha0 hFS hr
  have hd := identify_limit ho hdiff hFS hu
  have hA := continuous_candidate hcont hS
  obtain ⟨hreg, heq⟩ := regularity ho hA hd
  refine ⟨S, hS, hFS, hbound, hcenter, hreg, ?_, hu.congr_right heq.symm⟩
  intro i x hx
  change fderiv ℝ S x (EuclideanSpace.single i (1 : ℝ)) +
    B i x * S x - S x * B i x = 0
  rw [heq hx]
  exact candidate_parallel B S x i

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
      TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ S) atTop U := parallel_limit_on_open_window

end KnotHolonomy.ProofExecution20261113.OriginalTheOneCenterQuaternionLimitIsClassicallyParallelOnTheWindow
