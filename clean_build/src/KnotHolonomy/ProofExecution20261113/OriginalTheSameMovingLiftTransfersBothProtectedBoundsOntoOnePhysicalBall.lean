import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall

private theorem protectedIsometry (A : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (hA : A 1 = 1) (η q : ℝ) (hη : η = 1 ∨ η = -1)
    (v : Quaternion ℝ) (hv : ‖v‖ ≤ 2)
    (hb : 5 / 32 ≤ ‖(1 - q) • (η • v) + q • (1 : Quaternion ℝ)‖ ^ 2) :
    ‖η • A v‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q) • (η • A v) + q • (1 : Quaternion ℝ)‖ ^ 2 := by
  constructor
  · rcases hη with rfl | rfl <;> simpa using hv
  · have he := A.norm_map ((1 - q) • (η • v) + q • (1 : Quaternion ℝ))
    rw [map_add, map_smul, map_smul, map_smul, hA] at he
    rw [he]
    exact hb

theorem the_same_moving_lift_transfers_both_protected_bounds_onto_one_physical_ball :
∀ U W O : Set E4, IsOpen W → IsOpen O → O ⊆ U → W ⊆ U →
  volume.restrict W = volume.restrict U →
  ∀ η : ℝ, (η = 1 ∨ η = -1) →
  ∀ raw g : E4 → Quaternion ℝ,
  (∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
            (F Y : E4 → Quaternion ℝ), IsOpen U →
            (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) U) →
            ContinuousOn F U → ContinuousOn Y U →
            (∀ z ∈ U, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict U,
              F z = A z (raw (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g ∘ χ) U ∧
            ContinuousOn (g) (χ '' U) ∧
            (g =ᵐ[volume.restrict (χ '' U)] raw) ∧
            ∀ z ∈ U,
              A z (g (χ z)) = F z * Y z ∧
              ‖g (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g (χ z))‖⁻¹ • A z (g (χ z)))) →
  ∀ (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
  (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible ∧ A z 1 = 1) →
  (∀ u, ContinuousOn (fun z => A z u) W) →
  ∀ (w F Y : E4 → Quaternion ℝ) (q : E4 → ℝ),
  ContinuousOn F O → ContinuousOn Y O → (∀ z ∈ O, ‖Y z‖ = 1) →
  (∀ᵐ z ∂volume.restrict W, w z = η • A z (raw (χ z))) →
  F =ᵐ[volume.restrict O] (fun z => w z * (Y z)⁻¹) →
  (∀ z ∈ W, ‖g (χ z)‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • (η • g (χ z)) + q z • (1 : Quaternion ℝ)‖ ^ 2) →
  ∀ᵐ z ∂volume.restrict O, ‖w z‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • w z + q z • (1 : Quaternion ℝ)‖ ^ 2 := by
  intro U W O hW hO hOU _hWU hμ η hη raw g hread χ A hχ hA w F Y q hc hY hunit hw hF hb
  have twice (v : Quaternion ℝ) : η • (η • v) = v := by
    rcases hη with rfl | rfl <;> simp
  have hleft : (volume : Measure E4).restrict (O ∩ W) ≤ volume.restrict O :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hright : (volume : Measure E4).restrict (O ∩ W) ≤ volume.restrict W :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hae : ∀ᵐ z ∂volume.restrict (O ∩ W),
      η • F z = A z (raw (χ z)) * (Y z)⁻¹ := by
    filter_upwards [ae_mono hleft hF, ae_mono hright hw] with z hz he
    change F z = w z * (Y z)⁻¹ at hz
    rw [hz, he, ← smul_mul_assoc, twice]
  have h := hread (O ∩ W) χ A (fun z => η • F z) Y (hO.inter hW)
    (fun z hz => ⟨(hχ z hz.2).1, (hχ z hz.2).2.1⟩)
    (fun u => (hA u).mono inter_subset_right)
    ((continuousOn_const : ContinuousOn (fun _ : E4 => η) (O ∩ W)).smul (hc.mono inter_subset_left))
    (hY.mono inter_subset_left) (fun z hz => hunit z hz.1) hae
  have hmem : ∀ᵐ z ∂volume.restrict U, z ∈ W := by
    rw [← hμ]
    exact ae_restrict_mem hW.measurableSet
  have hle : (volume : Measure E4).restrict O ≤ volume.restrict U :=
    Measure.restrict_mono hOU le_rfl
  filter_upwards [ae_restrict_mem hO.measurableSet, ae_mono hle hmem, hF] with z hz ho he
  change F z = w z * (Y z)⁻¹ at he
  have hn : Y z ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit z hz]; exact one_ne_zero)
  have hframe : A z (g (χ z)) = (η • F z) * Y z := (h.2.2.2 z ⟨hz, ho⟩).1
  have hwg : η • A z (g (χ z)) = w z := by
    rw [hframe, ← smul_mul_assoc, twice, he, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  rw [← hwg]
  exact protectedIsometry (A z) (hχ z ho).2.2 η (q z) hη (g (χ z))
    (hb z ho).1 (hb z ho).2

private theorem checkedExpected :
  ∀ U W O : Set E4, IsOpen W → IsOpen O → O ⊆ U → W ⊆ U →
  volume.restrict W = volume.restrict U →
  ∀ η : ℝ, (η = 1 ∨ η = -1) →
  ∀ raw g : E4 → Quaternion ℝ,
  (∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
            (F Y : E4 → Quaternion ℝ), IsOpen U →
            (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) U) →
            ContinuousOn F U → ContinuousOn Y U →
            (∀ z ∈ U, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict U,
              F z = A z (raw (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g ∘ χ) U ∧
            ContinuousOn (g) (χ '' U) ∧
            (g =ᵐ[volume.restrict (χ '' U)] raw) ∧
            ∀ z ∈ U,
              A z (g (χ z)) = F z * Y z ∧
              ‖g (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g (χ z))‖⁻¹ • A z (g (χ z)))) →
  ∀ (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
  (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible ∧ A z 1 = 1) →
  (∀ u, ContinuousOn (fun z => A z u) W) →
  ∀ (w F Y : E4 → Quaternion ℝ) (q : E4 → ℝ),
  ContinuousOn F O → ContinuousOn Y O → (∀ z ∈ O, ‖Y z‖ = 1) →
  (∀ᵐ z ∂volume.restrict W, w z = η • A z (raw (χ z))) →
  F =ᵐ[volume.restrict O] (fun z => w z * (Y z)⁻¹) →
  (∀ z ∈ W, ‖g (χ z)‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • (η • g (χ z)) + q z • (1 : Quaternion ℝ)‖ ^ 2) →
  ∀ᵐ z ∂volume.restrict O, ‖w z‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • w z + q z • (1 : Quaternion ℝ)‖ ^ 2 := the_same_moving_lift_transfers_both_protected_bounds_onto_one_physical_ball

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall
