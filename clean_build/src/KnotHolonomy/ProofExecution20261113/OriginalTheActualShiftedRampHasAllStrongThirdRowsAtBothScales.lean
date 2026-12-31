import KnotHolonomy.ProofExecution20261113.OriginalTheSameRampHasOneRescaledDerivativeOnEveryLift
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
open OriginalTheSameRampHasOneRescaledDerivativeOnEveryLift
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedRampHasAllStrongThirdRowsAtBothScales

private theorem scalarColumn
    {x : E₄} (hx : x ∈ Metric.ball (0 : E₄) 1)
    (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hc : CauchySeq a) :
    StrongReadAt 3 x (fun n _ => a n) := by
  let f := fun n (_ : E₄) => a n
  have hs : ∀ n, ContDiffOn ℝ 1 (f n) univ := fun _ => contDiffOn_const
  have hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ (univ : Set E₄), ‖f n z‖ ≤ B := by
    refine ⟨1, zero_le_one, ?_⟩
    intro n z _
    change ‖a n‖ ≤ 1
    rw [Real.norm_of_nonneg (ha n).1]
    exact (ha n).2
  have hp : ∀ z ∈ (univ : Set E₄), CauchySeq (fun n => f n z) := fun _ _ => hc
  have gain :=
    (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      2 x hx).2.2 f univ isOpen_univ (mem_univ x) hs hb hp
  apply gain.1
  intro i _ _ j
  obtain ⟨congrRead, constRead, _, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      i x hx
  refine congrRead _ _ (constRead (0 : ℝ)) ?_
  refine Eventually.of_forall fun z n => ?_
  change 0 = fderiv ℝ (fun _ : E₄ => a n) z (EuclideanSpace.single j (1 : ℝ))
  rw [fderiv_const_apply]
  rfl

private theorem weightedProfile
    {x : E₄} (hx : x ∈ Metric.ball (0 : E₄) 1)
    {O : Set E₄} (hO : IsOpen O) (hxO : x ∈ O)
    {a : ℕ → ℝ} (ha : StrongReadAt 3 x (fun n _ => a n))
    (v : E₄ → ℝ) (hv : ContDiffOn ℝ ∞ v O) :
    StrongReadAt 3 x (fun n z => a n * v z) := by
  obtain ⟨congrRead, constRead, _, _, productRead⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  let I := ContinuousLinearMap.id ℝ ℝ
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] ℝ) I).comp
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ I)
  have hA : ContDiff ℝ ∞ (fun y : ℝ => A y) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := ℝ →L[ℝ] ℝ →L[ℝ] ℝ) A
  refine congrRead _ _ (productRead _ _ O (fun z => A (v z)) ha (constRead (1 : ℝ))
    hO hxO (hA.comp_contDiffOn hv)) ?_
  refine Eventually.of_forall fun z n => ?_
  change a n • (1 : ℝ) • v z = a n * v z
  rw [one_smul, smul_eq_mul]

private theorem affineProfile
    {x : E₄} (hx : x ∈ Metric.ball (0 : E₄) 1)
    {O : Set E₄} (hO : IsOpen O) (hxO : x ∈ O)
    {p u : ℕ → ℝ} (hp : StrongReadAt 3 x (fun n _ => p n))
    (hu : StrongReadAt 3 x (fun n _ => u n))
    (v : E₄ → ℝ) (hv : ContDiffOn ℝ ∞ v O)
    (q : ℕ → E₄ → ℝ) (hq : ∀ z ∈ O, ∀ n, q n z = p n + u n * v z) :
    StrongReadAt 3 x q := by
  have hvu := weightedProfile hx hO hxO hu v hv
  have pairRead :=
    (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      3 x hx).2.1 (fun n _ => p n) (fun n z => u n * v z) hp hvu
  let A : ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨congrRead, _, linearRead, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  refine congrRead _ q (linearRead A _ pairRead) ?_
  filter_upwards [hO.mem_nhds hxO] with z hz
  exact fun n => (hq z hz n).symm

private theorem affineCauchy
    {O : Set E₄} {p u : ℕ → ℝ} (hp : CauchySeq p)
    (hu : Tendsto u atTop (𝓝 0))
    (v : E₄ → ℝ) (q : ℕ → E₄ → ℝ)
    (hq : ∀ z ∈ O, ∀ n, q n z = p n + u n * v z) :
    ∀ z ∈ O, CauchySeq (fun n => q n z) := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hp
  intro z hz
  have hlim : Tendsto (fun n => p n + u n * v z) atTop (𝓝 (b + 0 * v z)) :=
    hb.add (hu.mul_const (v z))
  exact (hlim.congr (fun n => (hq z hz n).symm)).cauchySeq

private theorem profileRows
    {x : E₄} (hx : x ∈ Metric.ball (0 : E₄) 1)
    {O : Set E₄} (hO : IsOpen O) (hxO : x ∈ O)
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (hu : StrongReadAt 3 x (fun n _ => (L n : ℝ)⁻¹))
    (v : E₄ → ℝ) (hv : ContDiffOn ℝ ∞ v O)
    (q : ℕ → E₄ → ℝ)
    (he : ∀ n, ∀ z ∈ O, (L n : ℝ) • fderiv ℝ (q n) z = fderiv ℝ v z) :
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ i, StrongReadAt 3 x (dq i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => (L n : ℝ) * dq i n z) := by
  intro dq
  let row := fun (i : Fin 4) z => fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ v) O := hv.fderiv_of_isOpen hO (by simp)
  have hr : ∀ i, ContDiffOn ℝ ∞ (row i) O :=
    fun _ => hd.clm_apply contDiffOn_const
  have scaled : ∀ i n, ∀ z ∈ O, (L n : ℝ) * dq i n z = row i z := by
    intro i n z hz
    exact congrArg (fun A : E₄ →L[ℝ] ℝ => A (EuclideanSpace.single i (1 : ℝ))) (he n z hz)
  obtain ⟨congrRead, constRead, _, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  constructor
  · intro i
    refine congrRead _ _ (weightedProfile hx hO hxO hu (row i) (hr i)) ?_
    filter_upwards [hO.mem_nhds hxO] with z hz
    intro n
    have hpos : 0 < (L n : ℝ) := by exact_mod_cast hL n
    rw [← scaled i n z hz, inv_mul_cancel_left₀ hpos.ne']
  · intro i
    have hone : StrongReadAt 3 x (fun _ _ => (1 : ℝ)) := constRead 1
    refine congrRead _ _ (weightedProfile hx hO hxO (a := fun _ => 1) hone (row i) (hr i)) ?_
    filter_upwards [hO.mem_nhds hxO] with z hz
    intro n
    rw [one_mul, scaled i n z hz]

theorem the_actual_shifted_ramp_has_all_strong_third_rows_at_both_scales :
  ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n) → Tendsto L atTop atTop →
    CauchySeq (fun n => ((j n : ℝ) - (j₀ n : ℝ)) / (L n : ℝ)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ n, ContDiffOn ℝ 1 (q n) O) ∧
    (∀ n, ∀ z ∈ O, q n z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z ∈ O, CauchySeq (fun n => q n z)) ∧
    StrongReadAt 3 x q ∧
    (∀ i, StrongReadAt 3 x (dq i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => (L n : ℝ) * dq i n z) := by
  intro x hx O hO hxO s hs hsO j₀ L j hL hj htop hp θ global_q q dq
  have lift : ∀ n, ContDiffOn ℝ ∞ (q n) O ∧
      ∀ z ∈ O, 0 ≤ q n z ∧ q n z ≤ 1 ∧
        q n z = ((j n : ℝ) - (j₀ n : ℝ) + θ (s z)) / (L n : ℝ) ∧
        (L n : ℝ) • fderiv ℝ (q n) z = fderiv ℝ (θ ∘ s) z := by
    intro n
    exact the_same_ramp_has_one_rescaled_derivative_on_every_lift
      (j₀ n) (L n) (hL n) (j n) (hj n).1 (hj n).2 O s hO hs hsO
  have hqC : ∀ n, ContDiffOn ℝ 1 (q n) O :=
    fun n => (lift n).1.of_le (by simp)
  have hqI : ∀ n, ∀ z ∈ O, q n z ∈ Icc (0 : ℝ) 1 := by
    intro n z hz
    have h := (lift n).2 z hz
    exact ⟨h.1, h.2.1⟩
  let p := fun n => ((j n : ℝ) - (j₀ n : ℝ)) / (L n : ℝ)
  let u := fun n => (L n : ℝ)⁻¹
  have hpI : ∀ n, p n ∈ Icc (0 : ℝ) 1 := by
    intro n
    have hlo : (j₀ n : ℝ) ≤ (j n : ℝ) := by exact_mod_cast (hj n).1
    have hhi : (j n : ℝ) < (j₀ n : ℝ) + (L n : ℝ) := by exact_mod_cast (hj n).2
    have hpos : 0 < (L n : ℝ) := by exact_mod_cast hL n
    exact ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le,
      (div_le_one hpos).mpr (by linarith only [hhi])⟩
  have huI : ∀ n, u n ∈ Icc (0 : ℝ) 1 := by
    intro n
    have hle : 1 ≤ (L n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hL n)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hle), inv_le_one_of_one_le₀ hle⟩
  have hcast : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htop
  have hu : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
  have hpRead := scalarColumn hx p hpI hp
  have huRead := scalarColumn hx u huI hu.cauchySeq
  have hθ : ContDiff ℝ ∞ θ :=
    (tailCutoff_contDiff (25 / 2)).comp (contDiff_const.mul contDiff_id)
  have hv : ContDiffOn ℝ ∞ (θ ∘ s) O := hθ.comp_contDiffOn hs
  have hvalue : ∀ z ∈ O, ∀ n, q n z = p n + u n * (θ ∘ s) z := by
    intro z hz n
    rw [((lift n).2 z hz).2.2.1, add_div]
    change p n + θ (s z) / (L n : ℝ) = p n + (L n : ℝ)⁻¹ * θ (s z)
    rw [div_eq_mul_inv, mul_comm (θ (s z))]
  have hd : ∀ n, ∀ z ∈ O,
      (L n : ℝ) • fderiv ℝ (q n) z = fderiv ℝ (θ ∘ s) z :=
    fun n z hz => ((lift n).2 z hz).2.2.2
  exact ⟨hqC, hqI, affineCauchy hp hu (θ ∘ s) q hvalue,
    affineProfile hx hO hxO hpRead huRead (θ ∘ s) hv q hvalue,
    profileRows hx hO hxO L hL huRead (θ ∘ s) hv q hd⟩

private theorem checkedExpected :
  ∀ x ∈ Metric.ball (0 : E₄) 1, ∀ O : Set E₄, IsOpen O → x ∈ O →
    ∀ s : E₄ → ℝ, ContDiffOn ℝ ∞ s O →
    MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n) → Tendsto L atTop atTop →
    CauchySeq (fun n => ((j n : ℝ) - (j₀ n : ℝ)) / (L n : ℝ)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    (∀ n, ContDiffOn ℝ 1 (q n) O) ∧
    (∀ n, ∀ z ∈ O, q n z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z ∈ O, CauchySeq (fun n => q n z)) ∧
    StrongReadAt 3 x q ∧
    (∀ i, StrongReadAt 3 x (dq i)) ∧
    ∀ i, StrongReadAt 3 x (fun n z => (L n : ℝ) * dq i n z) := the_actual_shifted_ramp_has_all_strong_third_rows_at_both_scales

end KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedRampHasAllStrongThirdRowsAtBothScales
