import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales
import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 810000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology ContDiff InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "H₄" => Quaternion ℝ

open OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRampedQuaternionHasBothTrueResidualScales

open private gaugeWithRows thirdReadingOfRows realAction differenceReading sumReading from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

private theorem rampSmooth
    {O : Set D₄} {q : D₄ → ℝ} {W : D₄ → H₄}
    (hq : ContDiffOn ℝ 1 q O) (hW : ContDiffOn ℝ 1 W O) :
    ContDiffOn ℝ 1 (fun z => (1 - q z) • W z + q z • (1 : H₄)) O := by
  have hone : ContDiffOn ℝ 1 (fun _ : D₄ => (1 : ℝ)) O := contDiffOn_const
  exact ((hone.sub hq).smul hW).add (hq.smul_const (1 : H₄))

private theorem rampNorm
    (s : ℝ) (w : H₄) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(1 - s) • w + s • (1 : H₄)‖ ≤ ‖w‖ + 1 := by
  have hleft : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hright : 1 - s ≤ 1 := sub_le_self _ hs.1
  calc
    _ ≤ ‖(1 - s) • w‖ + ‖s • (1 : H₄)‖ := norm_add_le _ _
    _ = (1 - s) * ‖w‖ + s := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hleft, Real.norm_of_nonneg hs.1,
        norm_one, mul_one]
    _ ≤ 1 * ‖w‖ + 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hright (norm_nonneg _)) hs.2
    _ = ‖w‖ + 1 := by rw [one_mul]

private theorem rampBound
    {O : Set D₄} {q : ℕ → D₄ → ℝ} {W : ℕ → D₄ → H₄}
    (hq : ∀ n, ∀ z ∈ O, q n z ∈ Icc (0 : ℝ) 1)
    (hW : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ z ∈ O,
      ‖(1 - q n z) • W n z + q n z • (1 : H₄)‖ ≤ K := by
  obtain ⟨M, hM, hm⟩ := hW
  refine ⟨M + 1, add_nonneg hM zero_le_one, ?_⟩
  intro n z hz
  exact (rampNorm _ _ (hq n z hz)).trans (add_le_add (hm n z hz) le_rfl)

private theorem rampCauchy
    {s : ℕ → ℝ} {w : ℕ → H₄}
    (hs : CauchySeq s) (hw : CauchySeq w) :
    CauchySeq (fun n => (1 - s n) • w n + s n • (1 : H₄)) := by
  obtain ⟨s₀, hs₀⟩ := cauchySeq_tendsto_of_complete hs
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hw
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hQ : Tendsto (fun _ : ℕ => (1 : H₄)) atTop (𝓝 1) := tendsto_const_nhds
  have ht : Tendsto (fun n => (1 - s n) • w n + s n • (1 : H₄)) atTop
      (𝓝 ((1 - s₀) • w₀ + s₀ • (1 : H₄))) :=
    ((h1.sub hs₀).smul hw₀).add (hs₀.smul hQ)
  exact ht.cauchySeq

private theorem rampFDeriv
    {z : D₄} {q : D₄ → ℝ} {W : D₄ → H₄}
    (hq : DifferentiableAt ℝ q z) (hW : DifferentiableAt ℝ W z) (v : D₄) :
    fderiv ℝ (fun y => (1 - q y) • W y + q y • (1 : H₄)) z v =
      (1 - q z) • fderiv ℝ W z v + fderiv ℝ q z v • (1 - W z) := by
  have hl := (hq.hasFDerivAt.const_sub 1).smul hW.hasFDerivAt
  have hr := hq.hasFDerivAt.smul_const (1 : H₄)
  have hd := congrArg (fun A : D₄ →L[ℝ] H₄ => A v) (hl.add hr).fderiv
  refine hd.trans ?_
  change (1 - q z) • fderiv ℝ W z v + (-(fderiv ℝ q z v)) • W z +
    fderiv ℝ q z v • (1 : H₄) = _
  rw [neg_smul, smul_sub]
  abel

-- Keep the two sides of quaternion multiplication in their original order.
private theorem rampConnection
    (s : ℝ) (b c w : H₄) :
    b * ((1 - s) • w + s • (1 : H₄)) =
        (1 - s) • (b * w) + s • b ∧
    ((1 - s) • w + s • (1 : H₄)) * c =
        (1 - s) • (w * c) + s • c := by
  constructor
  · rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  · rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

private theorem rampRowIdentity
    (s t : ℝ) (b c w u a : H₄) (hc : c = b + a) :
    (1 - s) • (u - b * w + w * c) + t • (1 - w) =
      (1 - s) • u - s • a + t • (1 - w) -
        b * ((1 - s) • w + s • (1 : H₄)) +
        ((1 - s) • w + s • (1 : H₄)) * c := by
  obtain ⟨hl, hr⟩ := rampConnection s b c w
  have hsc : s • c = s • b + s • a := by rw [hc, smul_add]
  rw [hl, hr, hsc, smul_add, smul_sub]
  abel

private theorem rampRowAt
    {O : Set D₄} (hO : IsOpen O) {z : D₄} (hz : z ∈ O)
    {q : D₄ → ℝ} {W : D₄ → H₄}
    (hq : ContDiffOn ℝ 1 q O) (hW : ContDiffOn ℝ 1 W O)
    (v : D₄) (b c u a : H₄) (hc : c = b + a)
    (he : fderiv ℝ W z v = u - b * W z + W z * c) :
    fderiv ℝ (fun y => (1 - q y) • W y + q y • (1 : H₄)) z v =
      (1 - q z) • u - q z • a + fderiv ℝ q z v • (1 - W z) -
        b * ((1 - q z) • W z + q z • (1 : H₄)) +
        ((1 - q z) • W z + q z • (1 : H₄)) * c := by
  have hq' : DifferentiableAt ℝ q z :=
    (hq.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hz)
  have hW' : DifferentiableAt ℝ W z :=
    (hW.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hz)
  rw [rampFDeriv hq' hW', he]
  exact rampRowIdentity _ _ _ _ _ _ _ hc

private theorem rampRows
    {x : D₄} {O : Set D₄} (hO : IsOpen O) (hxO : x ∈ O)
    (B C T X : Fin 4 → ℕ → D₄ → H₄)
    (W : ℕ → D₄ → H₄) (q : ℕ → D₄ → ℝ)
    (hW : ∀ n, ContDiffOn ℝ 1 (W n) O)
    (hq : ∀ n, ContDiffOn ℝ 1 (q n) O)
    (he : ∀ᶠ z in 𝓝 x, ∀ n i,
      fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
        T i n z - B i n z * W n z + W n z * C i n z)
    (hc : ∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z) :
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : H₄)
    let dq := fun (i : Fin 4) n z =>
      fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    ∀ᶠ z in 𝓝 x, ∀ n i,
      fderiv ℝ (V n) z (EuclideanSpace.single i (1 : ℝ)) =
        (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z) -
          B i n z * V n z + V n z * C i n z := by
  intro V dq
  filter_upwards [hO.mem_nhds hxO, he, hc] with z hz hdz hcz
  intro n i
  exact rampRowAt hO hz (hq n) (hW n) (EuclideanSpace.single i (1 : ℝ))
    (B i n z) (C i n z) (T i n z) (X i n z) (hcz n i) (hdz n i)

private theorem complementAction
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {q : ℕ → D₄ → ℝ} {T : ℕ → D₄ → H₄}
    (hq : StrongReadAt 3 x q) (hT : StrongReadAt 3 x T) :
    StrongReadAt 3 x (fun n z => (1 - q n z) • T n z) := by
  have hd := differenceReading hx hT (realAction hx hq hT)
  obtain ⟨congrRead, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  refine congrRead _ _ hd (Eventually.of_forall ?_)
  intro z n
  rw [sub_smul, one_smul]

private theorem rampDifference
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {W : ℕ → D₄ → H₄} (hW : StrongReadAt 3 x W) :
    StrongReadAt 3 x (fun n z => 1 - W n z) := by
  have hone : StrongReadAt 3 x (fun _ _ => (1 : H₄)) :=
    (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx).2.1 (1 : H₄)
  exact differenceReading hx hone hW

private theorem rampReading
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {q t : ℕ → D₄ → ℝ} {T X W : ℕ → D₄ → H₄}
    (hq : StrongReadAt 3 x q)
    (hW : StrongReadAt 3 x (fun n z => 1 - W n z))
    (hT : StrongReadAt 3 x T) (hX : StrongReadAt 3 x X)
    (ht : StrongReadAt 3 x t) :
    StrongReadAt 3 x (fun n z =>
      (1 - q n z) • T n z - q n z • X n z + t n z • (1 - W n z)) := by
  have hleft := complementAction hx hq hT
  have hright := realAction hx hq hX
  have hrow := realAction hx ht hW
  exact sumReading hx (differenceReading hx hleft hright) hrow

private theorem rampScaleIdentity
    (l s t : ℝ) (u a w : H₄) :
    (1 - s) • (l • u) - s • (l • a) + (l * t) • (1 - w) =
      l • ((1 - s) • u - s • a + t • (1 - w)) := by
  rw [smul_add, smul_sub l, smul_comm l (1 - s), smul_comm l s, mul_smul]

-- L depends only on n. No reading for the sequence of scalars L is needed.
private theorem rampScaledReading
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    (L : ℕ → ℝ) (q t : ℕ → D₄ → ℝ) (T X W : ℕ → D₄ → H₄)
    (hq : StrongReadAt 3 x q)
    (hW : StrongReadAt 3 x (fun n z => 1 - W n z))
    (hT : StrongReadAt 3 x (fun n z => L n • T n z))
    (hX : StrongReadAt 3 x (fun n z => L n • X n z))
    (ht : StrongReadAt 3 x (fun n z => L n * t n z)) :
    StrongReadAt 3 x (fun n z =>
      L n • ((1 - q n z) • T n z - q n z • X n z + t n z • (1 - W n z))) := by
  have hr := rampReading hx (W := W) hq hW hT hX ht
  obtain ⟨congrRead, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  refine congrRead _ _ hr (Eventually.of_forall ?_)
  intro z n
  exact rampScaleIdentity (L n) (q n z) (t n z) (T n z) (X n z) (W n z)

theorem one_ramped_quaternion_has_both_true_residual_scales :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
    ∀ (B C T : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (T j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = T i n z - B i n z * W n z + W n z * C i n z) →
    ∀ (L : ℕ → ℝ) (X : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (q : ℕ → EuclideanSpace ℝ (Fin 4) → ℝ),
    (∀ i, StrongReadAt 3 x (X i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • X i n z)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • T i n z)) →
    (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z) →
    (∀ n, ContDiffOn ℝ 1 (q n) O) →
    (∀ n, ∀ z ∈ O, q n z ∈ Icc 0 1) →
    (∀ z ∈ O, CauchySeq (fun n => q n z)) →
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    StrongReadAt 3 x q →
    (∀ i, StrongReadAt 3 x (dq i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n * dq i n z)) →
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ n, ContDiffOn ℝ 1 (V n) O) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖V n z‖ ≤ M) ∧
    (∀ z ∈ O, CauchySeq (fun n => V n z)) ∧
    (∀ᶠ z in 𝓝 x, ∀ n i,
      fderiv ℝ (V n) z (EuclideanSpace.single i (1 : ℝ)) =
        R i n z - B i n z * V n z + V n z * C i n z) ∧
    (∀ i, StrongReadAt 3 x (R i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => L n • R i n z) := by
  intro x hx O hO hxO B C T W hB hC hT hW hbound hpoint d heq L X q hX hLX hLT
    hCX hq hunit hqpoint dq hqr hdq hLdq V R
  have hrows : StrongWithRowsAt 3 x W :=
    gaugeWithRows hx hO hxO B C T W hB hC hT hW hbound hpoint heq
  have hw : StrongReadAt 3 x W := thirdReadingOfRows hx hrows
  have hdiff : StrongReadAt 3 x (fun n z => 1 - W n z) := rampDifference hx hw
  refine ⟨?_, rampBound hunit hbound, ?_, ?_, ?_, ?_⟩
  · intro n
    exact rampSmooth (hq n) (hW n)
  · intro z hz
    exact rampCauchy (hqpoint z hz) (hpoint z hz)
  · exact rampRows hO hxO B C T X W q hW hq heq hCX
  · intro i
    exact rampReading hx (W := W) hqr hdiff (hT i) (hX i) (hdq i)
  · intro i
    exact rampScaledReading hx L q (dq i) (T i) (X i) W hqr hdiff (hLT i) (hLX i) (hLdq i)

private theorem checkedExpected :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
    ∀ (B C T : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (T j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = T i n z - B i n z * W n z + W n z * C i n z) →
    ∀ (L : ℕ → ℝ) (X : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (q : ℕ → EuclideanSpace ℝ (Fin 4) → ℝ),
    (∀ i, StrongReadAt 3 x (X i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • X i n z)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n • T i n z)) →
    (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i n z + X i n z) →
    (∀ n, ContDiffOn ℝ 1 (q n) O) →
    (∀ n, ∀ z ∈ O, q n z ∈ Icc 0 1) →
    (∀ z ∈ O, CauchySeq (fun n => q n z)) →
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    StrongReadAt 3 x q →
    (∀ i, StrongReadAt 3 x (dq i)) →
    (∀ i, StrongReadAt 3 x (fun n z => L n * dq i n z)) →
    let V := fun n z => (1 - q n z) • W n z + q n z • (1 : Quaternion ℝ)
    let R := fun i n z =>
      (1 - q n z) • T i n z - q n z • X i n z + dq i n z • (1 - W n z)
    (∀ n, ContDiffOn ℝ 1 (V n) O) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖V n z‖ ≤ M) ∧
    (∀ z ∈ O, CauchySeq (fun n => V n z)) ∧
    (∀ᶠ z in 𝓝 x, ∀ n i,
      fderiv ℝ (V n) z (EuclideanSpace.single i (1 : ℝ)) =
        R i n z - B i n z * V n z + V n z * C i n z) ∧
    (∀ i, StrongReadAt 3 x (R i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => L n • R i n z) := one_ramped_quaternion_has_both_true_residual_scales

end KnotHolonomy.ProofExecution20261113.OriginalOneRampedQuaternionHasBothTrueResidualScales
