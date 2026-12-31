import KnotHolonomy.ProofExecution20261113.OriginalOneRightGaugeMovesEveryActualPositiveCurvatureTest
import KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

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
open OriginalOneRightGaugeMovesEveryActualPositiveCurvatureTest
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "GaugeQ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFirstPhysicalTestAloneTransfersBothTheUnitComparisonAndTheResidual

open private restrictComparison restrictTest from
  KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

/-- Multiplication on the right must precede restriction. On the original
open set the inverse is continuous, and the difference is measurable even
though no regularity is imposed on the comparison outside this set. -/
private theorem comparisonDifference
    (O : Set E4) (hO : IsOpen O)
    (w b Y : E4 → GaugeQ) (hY : ContDiffOn ℝ 1 Y O)
    (hu : ∀ z ∈ O, ‖Y z‖ = 1) :
    let ν := (volume : Measure E4).restrict O
    let W := fun z => w z * (Y z)⁻¹
    let b' := fun z => b z * (Y z)⁻¹
    MemLp (w - b) 2 ν →
    eLpNorm (W - b') 2 ν = eLpNorm (w - b) 2 ν →
    MemLp (W - b') 2 ν ∧
      (∀ᵐ z ∂ν, ‖W z - b' z‖ = ‖w z - b z‖) := by
  intro ν W b' hwb _he
  have hne : ∀ z ∈ O, Y z ≠ 0 := by
    intro z hz hzero
    have hone := hu z hz
    rw [hzero, norm_zero] at hone
    exact zero_ne_one hone
  have hinv : AEStronglyMeasurable (fun z => (Y z)⁻¹) ν :=
    (hY.continuousOn.inv₀ hne).aestronglyMeasurable hO.measurableSet
  have hdiff : W - b' = fun z => (w - b) z * (Y z)⁻¹ := by
    funext z
    exact (sub_mul (w z) (b z) (Y z)⁻¹).symm
  have hm : AEStronglyMeasurable (W - b') ν := by
    rw [hdiff]
    exact hwb.aestronglyMeasurable.mul hinv
  have hn : ∀ᵐ z ∂ν, ‖W z - b' z‖ = ‖w z - b z‖ := by
    have hmem : ∀ᵐ z ∂ν, z ∈ O := ae_restrict_mem hO.measurableSet
    filter_upwards [hmem] with z hz
    change ‖w z * (Y z)⁻¹ - b z * (Y z)⁻¹‖ = _
    rw [← sub_mul, norm_mul, norm_inv, hu z hz, inv_one, mul_one]
  exact ⟨hwb.congr_norm hm (hn.mono fun _ hx => hx.symm), hn⟩

/-- The differentiated scalar multiple in the skew test vanishes as a
function, including its first derivative. No derivative of the test or of
the two connections needs to be evaluated here. -/
private theorem zeroScalarJet
    (A B : Fin 4 → E4 → GaugeQ) (φ : E4 → GaugeQ) (i : Fin 4) (z : E4) :
    fderiv ℝ (fun y => (0 : ℝ) • φ y) z (EuclideanSpace.single i (1 : ℝ)) +
      B i z * ((0 : ℝ) • φ z) - ((0 : ℝ) • φ z) * A i z = 0 := by
  have hz : (fun y => (0 : ℝ) • φ y) = fun _ => (0 : GaugeQ) := by
    funext y
    exact zero_smul ℝ (φ y)
  rw [hz, fderiv_const_apply, zero_smul, mul_zero, zero_mul, add_zero, sub_zero]
  rfl

/-- Use the two zero coefficient arrays in the three-test theorem.
Only the first row is supplied by the physical hypothesis. -/
private theorem transportOneSample
    (O : Set E4) (hO : IsOpen O) (hOB : O ⊆ Metric.ball (0 : E4) 1)
    (A B C r : Fin 4 → E4 → GaugeQ) (w b Y : E4 → GaugeQ) :
    let ν := (volume : Measure E4).restrict O
    let d := fun (i : Fin 4) (v : E4 → GaugeQ) (z : E4) =>
      fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → E4 → GaugeQ) i (φ : E4 → GaugeQ) z =>
      d i φ z + G i z * φ z - φ z * F i z
    (∀ i, ContinuousOn (A i) O) → (∀ i, ContinuousOn (B i) O) →
    MemLp w 2 ν → (∀ i, MemLp (r i) 2 ν) →
    ContDiffOn ℝ 1 Y O → (∀ z ∈ O, ‖Y z‖ = 1) →
    (∀ i z, z ∈ O → d i Y z + C i z * Y z = Y z * A i z) →
    (∀ᵐ z ∂ν, ‖b z‖ = 1) → MemLp (w - b) 2 ν →
    (∀ φ : E4 → GaugeQ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i, (∫ z, ⟪r i z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪w z, D A B i φ z⟫_ℝ ∂ν) = 0) →
    let W := fun z => w z * (Y z)⁻¹
    let b' := fun z => b z * (Y z)⁻¹
    let R := fun i z => r i z * (Y z)⁻¹
    (MemLp W 2 ν ∧ (∀ᵐ z ∂ν, ‖b' z‖ = 1) ∧ MemLp (W - b') 2 ν) ∧
    ((∀ᵐ z ∂ν, ‖W z - b' z‖ = ‖w z - b z‖) ∧
      eLpNorm (W - b') 2 ν = eLpNorm (w - b) 2 ν) ∧
    ∀ φ : E4 → GaugeQ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i, (∫ z, ⟪R i z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W z, D C B i φ z⟫_ℝ ∂ν) = 0 := by
  intro ν d D hA hB hw hr hY hu he hb hwb htest W b' R
  have hz : ∀ (φ : E4 → GaugeQ) i z, D A B i (fun y => (0 : ℝ) • φ y) z = 0 :=
    zeroScalarJet A B
  have hmove := one_right_gauge_moves_every_actual_positive_curvature_test
    O hO hOB A B hA hB w r hw hr
    (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => (0 : ℝ))
    (fun _ _ => continuousOn_const) (fun _ _ => contDiff_const)
  have hfull := hmove (by
    intro φ hφ hk hs
    refine ⟨htest φ hφ hk hs, ?_, ?_⟩
    · simp
    · change (∑ i, ∑ j,
        ((∫ z, ⟪r i z, D A B j (fun y => (0 : ℝ) • φ y) z⟫_ℝ ∂ν) -
         ∫ z, ⟪r j z, D A B i (fun y => (0 : ℝ) • φ y) z⟫_ℝ ∂ν)) = 0
      simp only [hz φ, inner_zero_right, integral_zero, sub_self, Finset.sum_const_zero])
    Y C hY hu he
  obtain ⟨hW, _, _, hcomp, hall⟩ := hfull
  obtain ⟨hnorm, hunit⟩ := hcomp b
  obtain ⟨hmem, hdiff⟩ := comparisonDifference O hO w b Y hY hu hwb hnorm
  refine ⟨⟨hW, hunit hb, hmem⟩, ⟨hdiff, hnorm⟩, ?_⟩
  intro φ hφ hk hs
  exact (hall φ hφ hk hs).1

/-- First restrict the transported test with its literal right product.
Only then can the supplied representative be used, since its equality
is known almost everywhere for the smaller measure alone. -/
private theorem readResidualOnSubset
    {S O : Set E4} (hso : S ⊆ O)
    (B C R T : Fin 4 → ℕ → E4 → GaugeQ) (W : ℕ → E4 → GaugeQ) :
    let ν := (volume : Measure E4).restrict O
    let μ := (volume : Measure E4).restrict S
    let d := fun (i : Fin 4) (φ : E4 → GaugeQ) (z : E4) =>
      fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
    let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
    (∀ n, ∀ᵐ z ∂μ, ∀ i, T i n z = R i n z) →
    (∀ n (φ : E4 → GaugeQ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i, (∫ z, ⟪R i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
    ∀ n (φ : E4 → GaugeQ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂μ) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂μ) = 0 := by
  intro ν μ d D hT htest n φ hφ hk hs i
  have hsmall := restrictTest hso B C R W htest n φ hφ hk hs i
  have he : (∫ z, ⟪T i n z, φ z⟫_ℝ ∂μ) = ∫ z, ⟪R i n z, φ z⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hT n] with z hz
    rw [hz i]
  rw [he]
  exact hsmall

theorem the_first_physical_test_alone_transfers_both_the_unit_comparison_and_the_residual :
  ∀ (O S : Set E4), IsOpen O → O ⊆ Metric.ball (0 : E4) 1 → S ⊆ O →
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
        let W := fun n z => w n z * (Y n z)⁻¹
        let b' := fun n z => b n z * (Y n z)⁻¹
        (∀ n, MemLp (W n) 2 μ ∧ (∀ᵐ z ∂μ, ‖b' n z‖ = 1) ∧ MemLp (W n - b' n) 2 μ) ∧
        Tendsto (fun n => (eLpNorm (W n - b' n) 2 μ).toReal) atTop (𝓝 0) ∧
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂μ) +
            (∫ z, ⟪W n z, D (fun j => C j n) (fun j => B j n) i φ z⟫_ℝ ∂μ) = 0) ∧
        ∀ n, (∀ᵐ z ∂ν, ‖W n z - b' n z‖ = ‖w n z - b n z‖) ∧
          eLpNorm (W n - b' n) 2 ν = eLpNorm (w n - b n) 2 ν := by
  intro O S hO hOB hso ν μ A B C r T w b Y d D hdata hlim W b'
  let R := fun i n z => r i n z * (Y n z)⁻¹
  have hlarge : ∀ n,
      (MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b' n z‖ = 1) ∧ MemLp (W n - b' n) 2 ν) ∧
      ((∀ᵐ z ∂ν, ‖W n z - b' n z‖ = ‖w n z - b n z‖) ∧
        eLpNorm (W n - b' n) 2 ν = eLpNorm (w n - b n) 2 ν) ∧
      (∀ᵐ z ∂μ, ∀ i, T i n z = R i n z) ∧
      ∀ φ : E4 → GaugeQ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i, (∫ z, ⟪R i n z, φ z⟫_ℝ ∂ν) +
          (∫ z, ⟪W n z, D (fun j => C j n) (fun j => B j n) i φ z⟫_ℝ ∂ν) = 0 := by
    intro n
    obtain ⟨hA, hB, hw, hr, hY, hu, he, hb, hwb, hT, ht⟩ := hdata n
    obtain ⟨hcomp, hnorm, hrow⟩ := transportOneSample O hO hOB
      (A n) (fun i => B i n) (fun i => C i n) (fun i => r i n)
      (w n) (b n) (Y n) hA hB hw hr hY hu he hb hwb ht
    exact ⟨hcomp, hnorm, hT, hrow⟩
  have hlimW : Tendsto (fun n => (eLpNorm (W n - b' n) 2 ν).toReal) atTop (𝓝 0) := by
    have hseq : (fun n => (eLpNorm (W n - b' n) 2 ν).toReal) =
        (fun n => (eLpNorm (w n - b n) 2 ν).toReal) := by
      funext n
      rw [(hlarge n).2.1.2]
    rw [hseq]
    exact hlim
  have hle : μ ≤ ν := Measure.restrict_mono hso le_rfl
  obtain ⟨hcomp, hsmall⟩ := restrictComparison hle W b' (fun n => (hlarge n).1) hlimW
  refine ⟨hcomp, hsmall, ?_, fun n => (hlarge n).2.1⟩
  exact readResidualOnSubset hso B C R T W
    (fun n => (hlarge n).2.2.1) (fun n => (hlarge n).2.2.2)

private theorem checkedExpected :
  ∀ (O S : Set E4), IsOpen O → O ⊆ Metric.ball (0 : E4) 1 → S ⊆ O →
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
        let W := fun n z => w n z * (Y n z)⁻¹
        let b' := fun n z => b n z * (Y n z)⁻¹
        (∀ n, MemLp (W n) 2 μ ∧ (∀ᵐ z ∂μ, ‖b' n z‖ = 1) ∧ MemLp (W n - b' n) 2 μ) ∧
        Tendsto (fun n => (eLpNorm (W n - b' n) 2 μ).toReal) atTop (𝓝 0) ∧
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂μ) +
            (∫ z, ⟪W n z, D (fun j => C j n) (fun j => B j n) i φ z⟫_ℝ ∂μ) = 0) ∧
        ∀ n, (∀ᵐ z ∂ν, ‖W n z - b' n z‖ = ‖w n z - b n z‖) ∧
          eLpNorm (W n - b' n) 2 ν = eLpNorm (w n - b n) 2 ν := the_first_physical_test_alone_transfers_both_the_unit_comparison_and_the_residual

end KnotHolonomy.ProofExecution20261113.OriginalTheFirstPhysicalTestAloneTransfersBothTheUnitComparisonAndTheResidual
