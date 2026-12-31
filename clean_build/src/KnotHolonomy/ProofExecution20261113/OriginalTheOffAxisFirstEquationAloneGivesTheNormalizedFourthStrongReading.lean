import KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
import KnotHolonomy.ProofExecution20261113.OriginalAClosedGaugeWindowKeepsOneSubsequenceAndAllFourClassicalRows
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
local notation "E4" => EuclideanSpace ℝ (Fin 4)

open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
open OriginalAClosedGaugeWindowKeepsOneSubsequenceAndAllFourClassicalRows
open OriginalTheVerySameNormalizedGaugeCarriesBothResidualScales

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisFirstEquationAloneGivesTheNormalizedFourthStrongReading

open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

theorem the_off_axis_first_equation_alone_gives_the_normalized_fourth_strong_reading :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T i)) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∀ v : ℕ → ℝ, (∀ i, StrongReadAt 3 x (fun n z => v n • T i n z)) →
        ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ (F : ℕ → E4 → Quaternion ℝ) (δ : ℝ),
          0 < δ ∧ Metric.ball x δ ⊆ U ∧
          (∀ n, F n =ᵐ[volume.restrict (Metric.ball x δ)] W (t n) ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x δ) ∧
            ∀ z ∈ Metric.ball x δ, 1 / 2 ≤ ‖F n z‖ ∧
              ∀ i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i (t n) z - B i (t n) z * F n z + F n z * C i (t n) z) ∧
          let L := fun n z => ‖F n z‖⁻¹
          let P := fun n z => L n z • F n z
          let α := fun (i : Fin 4) n z =>
            -((L n z • (T i (t n) z - ⟪P n z, T i (t n) z⟫_ℝ • P n z)) * star (P n z))
          (∀ n, ∀ z ∈ Metric.ball x δ, ‖P n z‖ = 1) ∧
          StrongWithRowsAt 3 x P ∧
          (∀ i, StrongReadAt 3 x (α i)) ∧
          ∀ i, StrongReadAt 3 x (fun n z => v (t n) • α i n z) := by
  intro split Z U hU hu x hx O ν B C T W b hB hC hT hre hm hl d D htest v hv
  obtain ⟨U', hu', hsub, r, L, hr, hL, hs, hclosed, hc, hb, hm', hl', htest'⟩ :=
    all_three_strong_rows_supply_one_window_for_the_off_axis_test
      split U hU hu x hx B C T W b hB hC hT hre hm hl htest
  obtain ⟨t, ht, F, hF, hbound, hpoint, hhalf⟩ :=
    a_closed_gauge_window_keeps_one_subsequence_and_all_four_classical_rows
      split U' hu' (hsub.trans hu) x r L hr hL hs hclosed
      B C T W b hc hb hm' hl' htest'
  let V := Metric.ball x (r / 2)
  have hpos : 0 < r / 2 := half_pos hr
  have hxV : x ∈ V := Metric.mem_ball_self hpos
  have hV : V ⊆ U := by
    intro z hz
    apply hsub
    apply hclosed
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith))
  have hn : V ∈ 𝓝 x := Metric.ball_mem_nhds x hpos
  have heq : ∀ᶠ z in 𝓝 x, ∀ n i,
      fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
        T i (t n) z - B i (t n) z * F n z + F n z * C i (t n) z := by
    filter_upwards [hn] with z hz
    exact fun n i => (hF n).2.2 i z hz
  have hlow : ∀ᶠ z in 𝓝 x, ∀ n, 1 / 2 ≤ ‖F n z‖ := by
    filter_upwards [hn] with z hz
    exact fun n => hhalf n z hz
  have htop := ht.tendsto_atTop
  have hstrong :=
    the_same_normalized_gauge_carries_both_residual_scales
      x (hu hx) V Metric.isOpen_ball hxV
      (fun i n => B i (t n)) (fun i n => C i (t n)) (fun i n => T i (t n)) F
      (fun i => reindexRead (hB i) t (Or.inr htop))
      (fun i => reindexRead (hC i) t (Or.inr htop))
      (fun i => reindexRead (hT i) t (Or.inr htop))
      (fun n => (hF n).2.1) hbound hpoint heq
      ⟨1 / 2, by norm_num, hlow⟩ (fun n => v (t n))
      (fun i => reindexRead (hv i) t (Or.inr htop))
  refine ⟨t, ht, F, r / 2, hpos, hV, ?_, ?_, hstrong⟩
  · intro n
    refine ⟨(hF n).1, (hF n).2.1, ?_⟩
    intro z hz
    exact ⟨hhalf n z hz, fun i => (hF n).2.2 i z hz⟩
  · intro n z hz
    have hf : 0 < ‖F n z‖ := lt_of_lt_of_le (by norm_num) (hhalf n z hz)
    change ‖‖F n z‖⁻¹ • F n z‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf),
      inv_mul_cancel₀ hf.ne']

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T i)) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∀ v : ℕ → ℝ, (∀ i, StrongReadAt 3 x (fun n z => v n • T i n z)) →
        ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ (F : ℕ → E4 → Quaternion ℝ) (δ : ℝ),
          0 < δ ∧ Metric.ball x δ ⊆ U ∧
          (∀ n, F n =ᵐ[volume.restrict (Metric.ball x δ)] W (t n) ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x δ) ∧
            ∀ z ∈ Metric.ball x δ, 1 / 2 ≤ ‖F n z‖ ∧
              ∀ i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i (t n) z - B i (t n) z * F n z + F n z * C i (t n) z) ∧
          let L := fun n z => ‖F n z‖⁻¹
          let P := fun n z => L n z • F n z
          let α := fun (i : Fin 4) n z =>
            -((L n z • (T i (t n) z - ⟪P n z, T i (t n) z⟫_ℝ • P n z)) * star (P n z))
          (∀ n, ∀ z ∈ Metric.ball x δ, ‖P n z‖ = 1) ∧
          StrongWithRowsAt 3 x P ∧
          (∀ i, StrongReadAt 3 x (α i)) ∧
          ∀ i, StrongReadAt 3 x (fun n z => v (t n) • α i n z) := the_off_axis_first_equation_alone_gives_the_normalized_fourth_strong_reading

end KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisFirstEquationAloneGivesTheNormalizedFourthStrongReading
