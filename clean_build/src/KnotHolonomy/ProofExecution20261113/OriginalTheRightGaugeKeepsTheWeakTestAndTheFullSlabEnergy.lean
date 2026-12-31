import KnotHolonomy.ProofExecution20261113.OriginalOneRightQuaternionGaugeMovesBothActualWeakFirstOrderEquations
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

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
open MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalOneRightQuaternionGaugeMovesBothActualWeakFirstOrderEquations

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRightGaugeKeepsTheWeakTestAndTheFullSlabEnergy

local notation "GaugeX" => EuclideanSpace ℝ (Fin 4)
local notation "GaugeQ" => Quaternion ℝ

private theorem keep_energy (ν : Measure GaugeX) (Y v : GaugeX → GaugeQ)
    (hi : AEStronglyMeasurable (fun x => (Y x)⁻¹) ν) (hv : MemLp v 2 ν)
    (hn : ∀ᵐ x ∂ν, ‖v x * (Y x)⁻¹‖ = ‖v x‖) :
    MemLp (fun x => v x * (Y x)⁻¹) 2 ν ∧
    eLpNorm (fun x => v x * (Y x)⁻¹) 2 ν = eLpNorm v 2 ν := by
  have hm : AEStronglyMeasurable (fun x => v x * (Y x)⁻¹) ν :=
    hv.aestronglyMeasurable.mul hi
  exact ⟨hv.congr_norm hm (hn.mono fun _ hx => hx.symm),
    eLpNorm_congr_norm_ae hm hv.aestronglyMeasurable hn⟩

private theorem comparison_energy (ν : Measure GaugeX) (Y w b : GaugeX → GaugeQ)
    (hy : AEStronglyMeasurable Y ν)
    (hi : AEStronglyMeasurable (fun x => (Y x)⁻¹) ν)
    (hne : ∀ᵐ x ∂ν, Y x ≠ 0)
    (hd : ∀ᵐ x ∂ν, ‖w x * (Y x)⁻¹ - b x * (Y x)⁻¹‖ = ‖w x - b x‖) :
    eLpNorm ((fun x => w x * (Y x)⁻¹) - (fun x => b x * (Y x)⁻¹)) 2 ν =
      eLpNorm (w - b) 2 ν := by
  let f := w - b
  let F : GaugeX → GaugeQ := fun x => w x * (Y x)⁻¹ - b x * (Y x)⁻¹
  change eLpNorm F 2 ν = eLpNorm f 2 ν
  have hF (x : GaugeX) : F x = f x * (Y x)⁻¹ := (sub_mul _ _ _).symm
  by_cases hf : AEStronglyMeasurable f ν
  · have hm : AEStronglyMeasurable F ν :=
      (hf.mul hi).congr (Filter.Eventually.of_forall fun x => (hF x).symm)
    exact eLpNorm_congr_norm_ae hm hf hd
  · have hm : ¬ AEStronglyMeasurable F ν := by
      intro h
      apply hf
      apply (h.mul hy).congr
      filter_upwards [hne] with x hx
      change F x * Y x = f x
      rw [hF, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable hf]

theorem the_right_gauge_keeps_the_weak_test_and_the_full_slab_energy :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4)))
      (Y : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)), ContDiffOn ℝ 1 Y U →
      (∀ x ∈ U, ‖Y x‖ = 1) →
    ∀ (A B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (g : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    let ν := μ.restrict U
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let test := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U
    let W := fun x => w x * (Y x)⁻¹
    let R := fun i x => r i x * (Y x)⁻¹
    (∀ i x, x ∈ U → d i Y x + C i x * Y x = Y x * A i x) →
    (∀ φ, test φ → ∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) →
    (∀ φ, test φ →
      (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) →
    MemLp w 2 ν → (∀ i, MemLp (r i) 2 ν) →
    MemLp W 2 ν ∧ eLpNorm W 2 ν = eLpNorm w 2 ν ∧
    (∀ i, MemLp (R i) 2 ν ∧ eLpNorm (R i) 2 ν = eLpNorm (r i) 2 ν) ∧
    (∀ b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
      let b' := fun x => b x * (Y x)⁻¹
      eLpNorm (W - b') 2 ν = eLpNorm (w - b) 2 ν ∧
      ((∀ᵐ x ∂ν, ‖b x‖ = 1) → ∀ᵐ x ∂ν, ‖b' x‖ = 1)) ∧
    (∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiffOn ℝ ∞ φ U → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪W x, D C B i φ x⟫_ℝ ∂ν) = 0) ∧
      (∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ ∂ν) = 0) := by
  intro U hU μ Y hY hunit A B C w r g ν d D test W R he hfirst hadjoint hw hr
  obtain ⟨_, _, _, _, _, hpoint, _, _, hD, hA⟩ :=
    one_right_quaternion_gauge_moves_both_actual_weak_first_order_equations
      U hU μ Y hY hunit A B C w r g he
  have hne (x : GaugeX) (hx : x ∈ U) : Y x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hunit x hx]; exact one_ne_zero)
  have hm : AEStronglyMeasurable Y ν :=
    hY.continuousOn.aestronglyMeasurable hU.measurableSet
  have hi : AEStronglyMeasurable (fun x => (Y x)⁻¹) ν :=
    (hY.continuousOn.inv₀ hne).aestronglyMeasurable hU.measurableSet
  have hmem : ∀ᵐ x ∂ν, x ∈ U := ae_restrict_mem hU.measurableSet
  have hw' := keep_energy ν Y w hi hw
    (hmem.mono fun x hx => (hpoint x hx).2.2.2.1)
  refine ⟨hw'.1, hw'.2, ?_, ?_, ?_⟩
  · intro i
    exact keep_energy ν Y (r i) hi (hr i)
      (hmem.mono fun x hx => ((hpoint x hx).2.2.2.2.2.1 i).1)
  · intro b
    refine ⟨comparison_energy ν Y w b hm hi (hmem.mono hne) ?_, ?_⟩
    · filter_upwards [hmem] with x hx
      exact (hpoint x hx).2.2.2.2.2.2 (w x) (b x)
    · intro hb
      filter_upwards [hmem, hb] with x hx hbx
      rw [norm_mul, norm_inv, hunit x hx, hbx, inv_one, one_mul]
  · intro φ hφ hc hs
    have hreg : ContDiffOn ℝ 1 φ U := by
      simpa using (contDiffOn_infty.mp hφ 1)
    have ht : test φ := ⟨hreg, hc, hs⟩
    exact ⟨hD hfirst φ ht, hA hadjoint φ ht⟩

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4)))
      (Y : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)), ContDiffOn ℝ 1 Y U →
      (∀ x ∈ U, ‖Y x‖ = 1) →
    ∀ (A B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (g : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    let ν := μ.restrict U
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let test := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U
    let W := fun x => w x * (Y x)⁻¹
    let R := fun i x => r i x * (Y x)⁻¹
    (∀ i x, x ∈ U → d i Y x + C i x * Y x = Y x * A i x) →
    (∀ φ, test φ → ∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) →
    (∀ φ, test φ →
      (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) →
    MemLp w 2 ν → (∀ i, MemLp (r i) 2 ν) →
    MemLp W 2 ν ∧ eLpNorm W 2 ν = eLpNorm w 2 ν ∧
    (∀ i, MemLp (R i) 2 ν ∧ eLpNorm (R i) 2 ν = eLpNorm (r i) 2 ν) ∧
    (∀ b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
      let b' := fun x => b x * (Y x)⁻¹
      eLpNorm (W - b') 2 ν = eLpNorm (w - b) 2 ν ∧
      ((∀ᵐ x ∂ν, ‖b x‖ = 1) → ∀ᵐ x ∂ν, ‖b' x‖ = 1)) ∧
    (∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiffOn ℝ ∞ φ U → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪W x, D C B i φ x⟫_ℝ ∂ν) = 0) ∧
      (∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ ∂ν) = 0) := the_right_gauge_keeps_the_weak_test_and_the_full_slab_energy

end KnotHolonomy.ProofExecution20261113.OriginalTheRightGaugeKeepsTheWeakTestAndTheFullSlabEnergy
