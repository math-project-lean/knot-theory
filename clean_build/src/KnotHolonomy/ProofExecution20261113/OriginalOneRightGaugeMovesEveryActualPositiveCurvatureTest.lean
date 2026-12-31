import KnotHolonomy.ProofExecution20261113.OriginalAllThreeQuaternionTestsExtendToTheSameCompactFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalOneRightQuaternionGaugeMovesBothActualWeakFirstOrderEquations
import KnotHolonomy.ProofExecution20261113.OriginalTheRightGaugeKeepsTheWeakTestAndTheFullSlabEnergy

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

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ContDiff
open MeasureTheory Filter
open KnotHolonomy.ProofExecution20261113
open OriginalAllThreeQuaternionTestsExtendToTheSameCompactFirstJet
open OriginalOneRightQuaternionGaugeMovesBothActualWeakFirstOrderEquations
open OriginalTheRightGaugeKeepsTheWeakTestAndTheFullSlabEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRightGaugeMovesEveryActualPositiveCurvatureTest

local notation "SlotPoint" => EuclideanSpace ℝ (Fin 4)
local notation "SlotQ" => Quaternion ℝ

private def derivSlot (A B : Fin 4 → SlotPoint → SlotQ) (i : Fin 4)
    (v : SlotPoint → SlotQ) (x : SlotPoint) : SlotQ :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)) + B i x * v x - v x * A i x

private theorem compact_test (U : Set SlotPoint) (φ : SlotPoint → SlotQ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U := by
  refine ⟨?_, hk, hs⟩
  have hreg : ContDiffOn ℝ ∞ φ U := hφ.contDiffOn
  simpa using contDiffOn_infty.mp hreg 1

private theorem scaled_test (U : Set SlotPoint) (φ : SlotPoint → SlotQ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (t : SlotPoint → ℝ) (ht : ContDiff ℝ ∞ t) :
    ContDiffOn ℝ 1 (fun x => t x • φ x) U ∧
      HasCompactSupport (fun x => t x • φ x) ∧ tsupport (fun x => t x • φ x) ⊆ U := by
  have hk' : HasCompactSupport (t • φ) := hk.smul_left
  exact compact_test U (fun x => t x • φ x) (ht.smul hφ) hk'
    ((tsupport_smul_subset_right t φ).trans hs)

-- Only the test function is multiplied by Y. In particular, c is not
-- differentiated in isolation and is not exchanged with the right connection.
private theorem scaled_transport (U : Set SlotPoint) (hU : IsOpen U)
    (Y : SlotPoint → SlotQ) (A B C r R : Fin 4 → SlotPoint → SlotQ)
    (hpair : ∀ b : SlotPoint → SlotQ,
      (ContDiffOn ℝ 1 b U ∧ HasCompactSupport b ∧ tsupport b ⊆ U) →
      ∀ x ∈ U, ∀ i j, ⟪R i x, derivSlot C B j b x⟫_ℝ =
        ⟪r i x, derivSlot A B j (fun z => b z * Y z) x⟫_ℝ)
    (φ : SlotPoint → SlotQ) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (t : SlotPoint → ℝ) (ht : ContDiff ℝ ∞ t) (i j : Fin 4) :
    let ν := volume.restrict U
    (∫ x, ⟪R i x, derivSlot C B j (fun z => t z • φ z) x⟫_ℝ ∂ν) =
      ∫ x, ⟪r i x, derivSlot A B j (fun z => t z • (φ z * Y z)) x⟫_ℝ ∂ν := by
  intro ν
  have hmul : (fun z => (t z • φ z) * Y z) = (fun z => t z • (φ z * Y z)) := by
    funext z
    exact Algebra.smul_mul_assoc (t z) (φ z) (Y z)
  rw [← hmul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact hpair (fun z => t z • φ z) (scaled_test U φ hφ hk hs t ht) x hx i j

theorem one_right_gauge_moves_every_actual_positive_curvature_test :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ (A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    ∀ (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    MemLp w 2 ν → (∀ i, MemLp (r i) 2 ν) →
    ∀ (g c : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContinuousOn (g i j) U) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let eq := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) ∧
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) ∧
      (∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪r j x, D A B i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0)
    (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → eq φ) →
    ∀ (Y : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    ContDiffOn ℝ 1 Y U → (∀ x ∈ U, ‖Y x‖ = 1) →
    (∀ i x, x ∈ U → d i Y x + C i x * Y x = Y x * A i x) →
    let W := fun x => w x * (Y x)⁻¹
    let R := fun i x => r i x * (Y x)⁻¹
    MemLp W 2 ν ∧ eLpNorm W 2 ν = eLpNorm w 2 ν ∧
    (∀ i, MemLp (R i) 2 ν ∧ eLpNorm (R i) 2 ν = eLpNorm (r i) 2 ν) ∧
    (∀ b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
      let b' := fun x => b x * (Y x)⁻¹
      eLpNorm (W - b') 2 ν = eLpNorm (w - b) 2 ν ∧
      ((∀ᵐ x ∂ν, ‖b x‖ = 1) → ∀ᵐ x ∂ν, ‖b' x‖ = 1)) ∧
    ∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪W x, D C B i φ x⟫_ℝ ∂ν) = 0) ∧
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ ∂ν) = 0) ∧
      (∑ i, ∑ j, ((∫ x, ⟪R i x, D C B j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D C B i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0) := by
  intro U hU hUB A B hA hB w r ν hw hr g c hg hc d D eq hsmooth Y C hY hunit he W R
  have htest := all_three_quaternion_tests_extend_to_the_same_compact_first_jet
    U hU hUB A B hA hB w r hw hr g c hg hc hsmooth
  obtain ⟨hW, hnW, hR, hcomp, hboth⟩ :=
    the_right_gauge_keeps_the_weak_test_and_the_full_slab_energy
      U hU volume Y hY hunit A B C w r g he
      (fun b hb => (htest b hb).1)
      (fun b hb => (htest b hb).2.1) hw hr
  refine ⟨hW, hnW, hR, hcomp, ?_⟩
  intro φ hφ hk hs
  have htwo := hboth φ hφ.contDiffOn hk hs
  refine ⟨htwo.1, htwo.2, ?_⟩
  obtain ⟨_, _, _, _, _, _, hmove, hpair, _, _⟩ :=
    one_right_quaternion_gauge_moves_both_actual_weak_first_order_equations
      U hU volume Y hY hunit A B C w r g he
  have hprod := (hmove φ (compact_test U φ hφ hk hs)).1
  have hskew := (htest (fun x => φ x * Y x) hprod).2.2
  have hentry := scaled_transport U hU Y A B C r R
    (fun b hb x hx => (hpair b hb x hx).2.1) φ hφ hk hs
  refine Eq.trans ?_ hskew
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (fun a b : ℝ => a - b)
    (hentry (c i j) (hc i j) i j) (hentry (c i j) (hc i j) j i)

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ (A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    ∀ (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    MemLp w 2 ν → (∀ i, MemLp (r i) 2 ν) →
    ∀ (g c : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContinuousOn (g i j) U) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let eq := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) ∧
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) ∧
      (∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪r j x, D A B i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0)
    (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → eq φ) →
    ∀ (Y : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    ContDiffOn ℝ 1 Y U → (∀ x ∈ U, ‖Y x‖ = 1) →
    (∀ i x, x ∈ U → d i Y x + C i x * Y x = Y x * A i x) →
    let W := fun x => w x * (Y x)⁻¹
    let R := fun i x => r i x * (Y x)⁻¹
    MemLp W 2 ν ∧ eLpNorm W 2 ν = eLpNorm w 2 ν ∧
    (∀ i, MemLp (R i) 2 ν ∧ eLpNorm (R i) 2 ν = eLpNorm (r i) 2 ν) ∧
    (∀ b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
      let b' := fun x => b x * (Y x)⁻¹
      eLpNorm (W - b') 2 ν = eLpNorm (w - b) 2 ν ∧
      ((∀ᵐ x ∂ν, ‖b x‖ = 1) → ∀ᵐ x ∂ν, ‖b' x‖ = 1)) ∧
    ∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪W x, D C B i φ x⟫_ℝ ∂ν) = 0) ∧
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ ∂ν) = 0) ∧
      (∑ i, ∑ j, ((∫ x, ⟪R i x, D C B j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D C B i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0) := one_right_gauge_moves_every_actual_positive_curvature_test

end KnotHolonomy.ProofExecution20261113.OriginalOneRightGaugeMovesEveryActualPositiveCurvatureTest
