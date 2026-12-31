import KnotHolonomy.ProofExecution20261113.OriginalTheFirstPhysicalTestAloneTransfersBothTheUnitComparisonAndTheResidual
import KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisFirstEquationAloneGivesTheNormalizedFourthStrongReading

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
open OriginalTheFirstPhysicalTestAloneTransfersBothTheUnitComparisonAndTheResidual
open OriginalTheOffAxisFirstEquationAloneGivesTheNormalizedFourthStrongReading

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitGaugeScalesAreReadFromTheSinglePhysicalFirstTest

theorem the_two_unit_gauge_scales_are_read_from_the_single_physical_first_test :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      ∀ O : Set E4, IsOpen O → O ⊆ Metric.ball (0 : E4) 1 →
      let S := U \ Z
      S ⊆ O →
      let ν := (volume : Measure E4).restrict O
      let μ := (volume : Measure E4).restrict S
      ∀ (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (B C r T : Fin 4 → ℕ → E4 → Quaternion ℝ) (w b Y : ℕ → E4 → Quaternion ℝ),
        let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))
        let D := fun (F G : Fin 4 → E4 → Quaternion ℝ) i (φ : E4 → Quaternion ℝ) z =>
          d i φ z + G i z * φ z - φ z * F i z
        (∀ n, (∀ i, ContinuousOn (A n i) O) ∧ (∀ i, ContinuousOn (B i n) O) ∧
          MemLp (w n) 2 ν ∧ (∀ i, MemLp (r i n) 2 ν) ∧ ContDiffOn ℝ 1 (Y n) O ∧
          (∀ z ∈ O, ‖Y n z‖ = 1) ∧
          (∀ i z, z ∈ O → d i (Y n) z + C i n z * Y n z = Y n z * A n i z) ∧
          (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 ν ∧
          (∀ᵐ z ∂μ, ∀ i, T i n z = r i n z * (Y n z)⁻¹) ∧
          ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            ∀ i, (∫ z, ⟪r i n z, φ z⟫_ℝ ∂ν) +
              (∫ z, ⟪w n z, D (A n) (fun j => B j n) i φ z⟫_ℝ ∂ν) = 0) →
        Tendsto (fun n => (eLpNorm (w n - b n) 2 ν).toReal) atTop (𝓝 0) →
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T i)) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        let W := fun n z => w n z * (Y n z)⁻¹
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
  intro split Z U hU hUB x hx O hO hOB S hso ν μ A B C r T w b Y d D hdata hlim hB hC hT hre W v hv
  obtain ⟨hcomp, hsmall, htest, _⟩ :=
    the_first_physical_test_alone_transfers_both_the_unit_comparison_and_the_residual
      O S hO hOB hso A B C r T w b Y hdata hlim
  exact the_off_axis_first_equation_alone_gives_the_normalized_fourth_strong_reading
    split U hU hUB x hx B C T W (fun n z => b n z * (Y n z)⁻¹)
    hB hC hT hre hcomp hsmall htest v hv

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      ∀ O : Set E4, IsOpen O → O ⊆ Metric.ball (0 : E4) 1 →
      let S := U \ Z
      S ⊆ O →
      let ν := (volume : Measure E4).restrict O
      let μ := (volume : Measure E4).restrict S
      ∀ (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (B C r T : Fin 4 → ℕ → E4 → Quaternion ℝ) (w b Y : ℕ → E4 → Quaternion ℝ),
        let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))
        let D := fun (F G : Fin 4 → E4 → Quaternion ℝ) i (φ : E4 → Quaternion ℝ) z =>
          d i φ z + G i z * φ z - φ z * F i z
        (∀ n, (∀ i, ContinuousOn (A n i) O) ∧ (∀ i, ContinuousOn (B i n) O) ∧
          MemLp (w n) 2 ν ∧ (∀ i, MemLp (r i n) 2 ν) ∧ ContDiffOn ℝ 1 (Y n) O ∧
          (∀ z ∈ O, ‖Y n z‖ = 1) ∧
          (∀ i z, z ∈ O → d i (Y n) z + C i n z * Y n z = Y n z * A n i z) ∧
          (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 ν ∧
          (∀ᵐ z ∂μ, ∀ i, T i n z = r i n z * (Y n z)⁻¹) ∧
          ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            ∀ i, (∫ z, ⟪r i n z, φ z⟫_ℝ ∂ν) +
              (∫ z, ⟪w n z, D (A n) (fun j => B j n) i φ z⟫_ℝ ∂ν) = 0) →
        Tendsto (fun n => (eLpNorm (w n - b n) 2 ν).toReal) atTop (𝓝 0) →
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T i)) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        let W := fun n z => w n z * (Y n z)⁻¹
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
          ∀ i, StrongReadAt 3 x (fun n z => v (t n) • α i n z) := the_two_unit_gauge_scales_are_read_from_the_single_physical_first_test

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitGaugeScalesAreReadFromTheSinglePhysicalFirstTest
