import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import Mathlib.Analysis.Quaternion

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

private theorem bilinearReading
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1) {k : ℕ}
    (T : E →L[ℝ] F →L[ℝ] G)
    {f : ℕ → D₄ → E} {g : ℕ → D₄ → F}
    (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => T (f n z) (g n z)) := by
  obtain ⟨_, _, _, _, product⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx
  exact product f g univ (fun _ => T) hf hg isOpen_univ (mem_univ _) contDiffOn_const

private theorem quaternionProduct
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1) {k : ℕ}
    {f g : ℕ → D₄ → H₄}
    (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => f n z * g n z) :=
  bilinearReading hx (ContinuousLinearMap.mul ℝ H₄) hf hg

private theorem realAction
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1) {k : ℕ}
    {f : ℕ → D₄ → ℝ} {g : ℕ → D₄ → H₄}
    (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => f n z • g n z) :=
  bilinearReading hx (ContinuousLinearMap.lsmul ℝ ℝ (E := H₄)) hf hg

private theorem realPairing
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1) {k : ℕ}
    {f g : ℕ → D₄ → H₄}
    (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => ⟪f n z, g n z⟫_ℝ) := by
  let T : H₄ →L[ℝ] H₄ →L[ℝ] ℝ := innerSL ℝ
  exact bilinearReading hx T hf hg

private theorem differenceReading
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1) {k : ℕ}
    {f g : ℕ → D₄ → H₄}
    (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => f n z - g n z) := by
  have hpair :=
    (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      k x hx).2.1 f g hf hg
  let A : H₄ × H₄ →L[ℝ] H₄ :=
    ContinuousLinearMap.fst ℝ H₄ H₄ - ContinuousLinearMap.snd ℝ H₄ H₄
  exact
    (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx).2.2.1 A _ hpair

private theorem sumReading
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1) {k : ℕ}
    {f g : ℕ → D₄ → H₄}
    (hf : StrongReadAt k x f) (hg : StrongReadAt k x g) :
    StrongReadAt k x (fun n z => f n z + g n z) := by
  have hpair :=
    (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      k x hx).2.1 f g hf hg
  let A : H₄ × H₄ →L[ℝ] H₄ :=
    ContinuousLinearMap.fst ℝ H₄ H₄ + ContinuousLinearMap.snd ℝ H₄ H₄
  exact
    (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx).2.2.1 A _ hpair

private theorem conjugateReading
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1) {k : ℕ}
    {f : ℕ → D₄ → H₄} (hf : StrongReadAt k x f) :
    StrongReadAt k x (fun n z => star (f n z)) := by
  let A : H₄ →ₗ[ℝ] H₄ :=
    { toFun := star
      map_add' := fun a b => star_add a b
      map_smul' := fun r q => Quaternion.star_smul r q }
  let T := A.mkContinuous 1 (fun q => by
    change ‖star q‖ ≤ 1 * ‖q‖
    rw [Quaternion.norm_star, one_mul])
  exact
    (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx).2.2.1 T f hf

private theorem gaugeEquationRow
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {B C R W : ℕ → D₄ → H₄}
    (hB : StrongReadAt 3 x B)
    (hC : StrongReadAt 3 x C)
    (hR : StrongReadAt 3 x R)
    (k : ℕ) (hk : k ≤ 3) (hW : StrongReadAt k x W) :
    StrongReadAt k x (fun n z => R n z - B n z * W n z + W n z * C n z) := by
  obtain ⟨lower, _⟩ :=
    local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      3 x hx
  have leftProduct : StrongReadAt k x (fun n z => B n z * W n z) :=
    quaternionProduct hx (lower B hB k hk) hW
  have rightProduct : StrongReadAt k x (fun n z => W n z * C n z) :=
    quaternionProduct hx hW (lower C hC k hk)
  exact sumReading hx (differenceReading hx (lower R hR k hk) leftProduct) rightProduct

private theorem gaugeWithRows
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {O : Set D₄} (hO : IsOpen O) (hxO : x ∈ O)
    (B C R : Fin 4 → ℕ → D₄ → H₄) (W : ℕ → D₄ → H₄)
    (hB : ∀ j, StrongReadAt 3 x (B j))
    (hC : ∀ j, StrongReadAt 3 x (C j))
    (hR : ∀ j, StrongReadAt 3 x (R j))
    (hW : ∀ n, ContDiffOn ℝ 1 (W n) O)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M)
    (hpoint : ∀ z ∈ O, CauchySeq (fun n => W n z))
    (heq : ∀ᶠ z in 𝓝 x, ∀ n (i : Fin 4),
      fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
        R i n z - B i n z * W n z + W n z * C i n z) :
    StrongWithRowsAt 3 x W := by
  let d := fun (i : Fin 4) n z =>
    fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
  have step (k : ℕ) (hk : k ≤ 3) (hw : StrongReadAt k x W) (i : Fin 4) :
      StrongReadAt k x (d i) := by
    have hr := gaugeEquationRow hx (hB i) (hC i) (hR i) k hk hw
    obtain ⟨congrRead, _⟩ :=
      local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
        k x hx
    refine congrRead _ (d i) hr ?_
    filter_upwards [heq] with z hz
    exact fun n => (hz n i).symm
  have hfour : StrongReadAt (3+1) x W :=
    ((local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      3 x hx).2.2 W O hO hxO hW hbound hpoint).1 step
  have hthree : StrongReadAt 3 x W :=
    (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      (3+1) x hx).1 W hfour 3 (Nat.le_succ 3)
  exact ⟨⟨O, hO, hxO, hW⟩, hfour, step 3 le_rfl hthree⟩

private theorem squareLowerBound
    {x : D₄} {W : ℕ → D₄ → H₄}
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖W n z‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in 𝓝 x, ∀ n, ε ≤ ⟪W n z, W n z⟫_ℝ := by
  obtain ⟨δ, hδ, hlow⟩ := hpos
  refine ⟨δ * δ, mul_pos hδ hδ, ?_⟩
  filter_upwards [hlow] with z hz
  intro n
  rw [real_inner_self_eq_norm_mul_norm]
  exact mul_le_mul (hz n) (hz n) hδ.le (norm_nonneg _)

private theorem inverseLengthWithRows
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {W : ℕ → D₄ → H₄} (hw : StrongWithRowsAt 3 x W)
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖W n z‖) :
    StrongWithRowsAt 3 x (fun n z => ‖W n z‖⁻¹) := by
  let T : H₄ →L[ℝ] H₄ →L[ℝ] ℝ := innerSL ℝ
  let a := fun n z => ⟪W n z, W n z⟫_ℝ
  obtain ⟨congrRows, _, _, productRows, inverseRoot⟩ :=
    the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      3 x hx
  have ha : StrongWithRowsAt 3 x a := productRows W W T hw hw
  have hroot : StrongWithRowsAt 3 x (fun n z => (Real.sqrt (a n z))⁻¹) :=
    inverseRoot a ha (squareLowerBound hpos)
  refine congrRows _ _ hroot (Eventually.of_forall fun z n => ?_)
  exact congrArg (fun t : ℝ => t⁻¹) (norm_eq_sqrt_real_inner (W n z)).symm

private theorem normalizedWithRows
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {L : ℕ → D₄ → ℝ} {W : ℕ → D₄ → H₄}
    (hl : StrongWithRowsAt 3 x L) (hw : StrongWithRowsAt 3 x W) :
    StrongWithRowsAt 3 x (fun n z => L n z • W n z) := by
  let T : ℝ →L[ℝ] H₄ →L[ℝ] H₄ := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨_, _, _, productRows, _⟩ :=
    the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      3 x hx
  exact productRows L W T hl hw

private theorem thirdReadingOfRows
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {f : ℕ → D₄ → E} (hf : StrongWithRowsAt 3 x f) :
    StrongReadAt 3 x f := by
  have hfour : StrongReadAt (3+1) x f := hf.2.1
  exact
    (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      (3+1) x hx).1 f hfour 3 (Nat.le_succ 3)

private theorem transverseResidual
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {P S : ℕ → D₄ → H₄}
    (hp : StrongReadAt 3 x P) (hs : StrongReadAt 3 x S) :
    StrongReadAt 3 x (fun n z => S n z - ⟪P n z, S n z⟫_ℝ • P n z) := by
  have hcomponent : StrongReadAt 3 x (fun n z => ⟪P n z, S n z⟫_ℝ) :=
    realPairing hx hp hs
  have hradius : StrongReadAt 3 x (fun n z => ⟪P n z, S n z⟫_ℝ • P n z) :=
    realAction hx hcomponent hp
  exact differenceReading hx hs hradius

private theorem signedResidualReading
    {x : D₄} (hx : x ∈ Metric.ball (0 : D₄) 1)
    {L : ℕ → D₄ → ℝ} {P : ℕ → D₄ → H₄}
    (hl : StrongWithRowsAt 3 x L) (hp : StrongWithRowsAt 3 x P)
    (S : ℕ → D₄ → H₄) (hs : StrongReadAt 3 x S) :
    StrongReadAt 3 x (fun n z =>
      -((L n z • (S n z - ⟪P n z, S n z⟫_ℝ • P n z)) * star (P n z))) := by
  have hL := thirdReadingOfRows hx hl
  have hP := thirdReadingOfRows hx hp
  have hperp := transverseResidual hx hP hs
  have hscaled : StrongReadAt 3 x (fun n z =>
      L n z • (S n z - ⟪P n z, S n z⟫_ℝ • P n z)) :=
    realAction hx hL hperp
  have hstar : StrongReadAt 3 x (fun n z => star (P n z)) :=
    conjugateReading hx hP
  have hprod := quaternionProduct hx hscaled hstar
  let neg : H₄ →L[ℝ] H₄ := -(ContinuousLinearMap.id ℝ H₄)
  exact
    (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx).2.2.1 neg _ hprod

theorem the_same_gauge_and_its_normalization_gain_one_order_from_the_actual_residual :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
    ∀ (B C R : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (R j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = R i n z - B i n z * W n z + W n z * C i n z) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖W n z‖) →
    let L := fun n z => ‖W n z‖⁻¹
    let P := fun n z => L n z • W n z
    StrongWithRowsAt 3 x W ∧
    StrongWithRowsAt 3 x L ∧
    StrongWithRowsAt 3 x P ∧
    ∀ i, StrongReadAt 3 x (fun n z =>
      -((L n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))) := by
  intro x hx O hO hxO B C R W hB hC hR hW hbound hpoint d heq hpos L P
  have hw : StrongWithRowsAt 3 x W :=
    gaugeWithRows hx hO hxO B C R W hB hC hR hW hbound hpoint heq
  have hl : StrongWithRowsAt 3 x L :=
    inverseLengthWithRows hx hw hpos
  have hp : StrongWithRowsAt 3 x P :=
    normalizedWithRows hx hl hw
  refine ⟨hw, hl, hp, ?_⟩
  intro i
  exact signedResidualReading hx hl hp (R i) (hR i)

private theorem checkedExpected :
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ∀ O : Set (EuclideanSpace ℝ (Fin 4)), IsOpen O → x ∈ O →
    ∀ (B C R : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (W : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    (∀ j, StrongReadAt 3 x (B j)) →
    (∀ j, StrongReadAt 3 x (C j)) →
    (∀ j, StrongReadAt 3 x (R j)) →
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖W n z‖ ≤ M) →
    (∀ z ∈ O, CauchySeq (fun n => W n z)) →
    let d := fun (i : Fin 4) n z => fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ᶠ z in 𝓝 x, ∀ n i, d i n z = R i n z - B i n z * W n z + W n z * C i n z) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ ‖W n z‖) →
    let L := fun n z => ‖W n z‖⁻¹
    let P := fun n z => L n z • W n z
    StrongWithRowsAt 3 x W ∧
    StrongWithRowsAt 3 x L ∧
    StrongWithRowsAt 3 x P ∧
    ∀ i, StrongReadAt 3 x (fun n z =>
      -((L n z • (R i n z - ⟪P n z, R i n z⟫_ℝ • P n z)) * star (P n z))) := the_same_gauge_and_its_normalization_gain_one_order_from_the_actual_residual

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual
