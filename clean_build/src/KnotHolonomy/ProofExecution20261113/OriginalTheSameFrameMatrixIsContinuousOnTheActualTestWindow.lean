import KnotHolonomy.ProofExecution20261113.OriginalOneInverseReadsTheShiftedFrameAndItsWholePhysicalGram
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open KnotHolonomy.ProofExecution20261113
open scoped Matrix
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "F4" => ℝ × EuclideanSpace ℝ (Fin 3)
local notation "axis4" => EuclideanSpace.basisFun (Fin 4) ℝ

open OriginalOneInverseReadsTheShiftedFrameAndItsWholePhysicalGram

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFrameMatrixIsContinuousOnTheActualTestWindow

-- The inverse map is used only at the invertible values on U.
private theorem continuous_inverse_frame
    (U : Set E4) (D : E4 → E4 →L[ℝ] F4) (B : Fin 4 → E4 → F4)
    (hD : ContinuousOn D U) (hB : ∀ k, ContinuousOn (B k) U)
    (hi : ∀ z ∈ U, (D z).IsInvertible) :
    ∀ k, ContinuousOn (fun z => ContinuousLinearMap.inverse (D z) (B k z)) U := by
  have hinv : ContinuousOn (fun z => ContinuousLinearMap.inverse (D z)) U := by
    intro z hz
    have hc := ((hi z hz).contDiffAt_map_inverse (n := 1)).continuousAt
    exact hc.comp_continuousWithinAt (hD z hz)
  intro k
  exact hinv.clm_apply (hB k)

private theorem continuous_entries
    (s : ℝ) (U : Set E4)
    (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (v : E4 → Fin 4 → E4)
    (hG : ∀ i j, ContinuousOn (fun z => G z i j) U)
    (hv : ∀ k, ContinuousOn (fun z => v z k) U) :
    let R : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of (fun i k => v z k i)
    let H := fun z => (s ^ 2) • G z
    let M := fun z => (R z)ᵀ * H z
    ∀ k i, ContinuousOn (fun z => M z k i) U := by
  intro R H M k i
  have hcoord (j : Fin 4) : ContinuousOn (fun z => v z k j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn (hv k)
  have hentry (z : E4) :
      M z k i = ∑ j, v z k j * (s ^ 2 * G z j i) := by
    exact rfl
  simp only [hentry]
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (hcoord j).mul (continuousOn_const.mul (hG j i))

theorem the_same_frame_matrix_is_continuous_on_the_actual_test_window :
    ∀ (s K : ℝ), 0 < s → 0 ≤ K →
    ∀ (U : Set E4) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
      (D : E4 → E4 →L[ℝ] F4) (B : Fin 4 → E4 → F4)
      (g : E4 → E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ),
    ContinuousOn D U →
    (∀ k, ContinuousOn (B k) U) →
    (∀ i j, ContinuousOn (fun z => G z i j) U) →
    let v := fun z k => ContinuousLinearMap.inverse (D z) (B k z)
    let R : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of (fun i k => v z k i)
    let H := fun z => (s ^ 2) • G z
    let M := fun z => (R z)ᵀ * H z
    (∀ z ∈ U, (D z).IsInvertible ∧
      (∀ i j, g z (axis4 i) (axis4 j) = H z i j) ∧
      (∀ k l, g z (v z k) (v z l) = if k = l then 1 else 0) ∧
      (∀ i, s ^ 2 * G z i i ≤ K ^ 2)) →
    (∀ k i, ContinuousOn (fun z => M z k i) U) ∧
    ∀ z ∈ U,
      M z * R z = 1 ∧ R z * M z = 1 ∧ (M z)ᵀ * M z = H z ∧
      (∀ i k, |M z k i| ≤ K) ∧
      (∀ i, axis4 i = ∑ k, M z k i • v z k) ∧
      (∀ i, D z (axis4 i) = ∑ k, M z k i • B k z) ∧
      ∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
        R z = (s ^ 2)⁻¹ • (G' * (M z)ᵀ) := by
  intro s K hs hK U G D B g hD hB hG v R H M h
  have hv : ∀ k, ContinuousOn (fun z => v z k) U :=
    continuous_inverse_frame U D B hD hB (fun z hz => (h z hz).1)
  refine ⟨continuous_entries s U G v hG hv, ?_⟩
  intro z hz
  obtain ⟨hi, haxes, ho, hdiag⟩ := h z hz
  exact one_inverse_reads_the_shifted_frame_and_its_whole_physical_gram
    s K hs hK (G z) (D z) (fun k => B k z) (g z) hi haxes ho hdiag

private theorem checkedExpected :
  ∀ (s K : ℝ), 0 < s → 0 ≤ K →
    ∀ (U : Set E4) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
      (D : E4 → E4 →L[ℝ] F4) (B : Fin 4 → E4 → F4)
      (g : E4 → E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ),
    ContinuousOn D U →
    (∀ k, ContinuousOn (B k) U) →
    (∀ i j, ContinuousOn (fun z => G z i j) U) →
    let v := fun z k => ContinuousLinearMap.inverse (D z) (B k z)
    let R : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of (fun i k => v z k i)
    let H := fun z => (s ^ 2) • G z
    let M := fun z => (R z)ᵀ * H z
    (∀ z ∈ U, (D z).IsInvertible ∧
      (∀ i j, g z (axis4 i) (axis4 j) = H z i j) ∧
      (∀ k l, g z (v z k) (v z l) = if k = l then 1 else 0) ∧
      (∀ i, s ^ 2 * G z i i ≤ K ^ 2)) →
    (∀ k i, ContinuousOn (fun z => M z k i) U) ∧
    ∀ z ∈ U,
      M z * R z = 1 ∧ R z * M z = 1 ∧ (M z)ᵀ * M z = H z ∧
      (∀ i k, |M z k i| ≤ K) ∧
      (∀ i, axis4 i = ∑ k, M z k i • v z k) ∧
      (∀ i, D z (axis4 i) = ∑ k, M z k i • B k z) ∧
      ∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
        R z = (s ^ 2)⁻¹ • (G' * (M z)ᵀ) := the_same_frame_matrix_is_continuous_on_the_actual_test_window

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFrameMatrixIsContinuousOnTheActualTestWindow
