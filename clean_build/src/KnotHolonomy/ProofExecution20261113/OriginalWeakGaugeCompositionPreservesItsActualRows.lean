import KnotHolonomy.ProofExecution20261113.OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeCompositionPreservesItsActualRows

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (V FirstJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Sphere σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def RealizesGaugeAction (Y : Submodule ℝ (Jet Matrix2)) (X : Submodule ℝ FirstJet)
    (act : (Fin 4 → X) → Y → (Fin 4 → X)) : Prop :=
  ∀ (v : Y) (U : E4 → SU2),
    ((fun x : E4 => v.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    ∀ a : Fin 4 → X, ∀ᵐ x ∂μ,
      actualGaugeRows (U x) (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
        (fun i => v.val.2.1 i x) (fun k i => v.val.2.2 i k x)
        (fun i => (act a v i).val.1 x) (fun k i => (act a v i).val.2 k x)

def ExpectedActualSuccessiveWeakGaugesKeepTheirComposition : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Y : Submodule ℝ (Jet Matrix2)), (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∃ (mul : Y →L[ℝ] Y →L[ℝ] Y) (C : ℝ), 0 < C ∧
      (∀ w v : Y, ‖mul w v‖ ≤ C * ‖w‖ * ‖v‖) ∧
      (∀ w v : Y,
        let b := (mul w v).val
        ((fun x : E4 => b.1 x) =ᵐ[μ] fun x => w.val.1 x * v.val.1 x) ∧
        (∀ i, (fun x : E4 => b.2.1 i x) =ᵐ[μ]
          fun x => w.val.2.1 i x * v.val.1 x + w.val.1 x * v.val.2.1 i x) ∧
        ∀ i j, (fun x : E4 => b.2.2 i j x) =ᵐ[μ]
          fun x => w.val.2.2 i j x * v.val.1 x + w.val.2.1 i x * v.val.2.1 j x +
            (w.val.2.1 j x * v.val.2.1 i x + w.val.1 x * v.val.2.2 i j x)) ∧
      ∀ (X : Submodule ℝ FirstJet) (tr : X →L[ℝ] Lp V 3 σ)
        (act : (Fin 4 → X) → Y → (Fin 4 → X)),
        actualTraceGraph X tr → RealizesGaugeAction Y X act →
        ∀ (w v : Y) (H U : E4 → SU2),
          AEMeasurable H μ → AEMeasurable U μ →
          ((fun x : E4 => w.val.1 x) =ᵐ[μ] fun x => (H x : Matrix2)) →
          ((fun x : E4 => v.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
          AEMeasurable (fun x => H x * U x) μ ∧
          ((fun x : E4 => (mul w v).val.1 x) =ᵐ[μ] fun x => ((H x * U x : SU2) : Matrix2)) ∧
          ∀ a, act (act a v) w = act a (mul w v)

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weak)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (the_same_actual_first_weak_row_has_unique_derivative)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead transformedValue the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
  (the_same_bilinear_product_acts_on_the_actual_second_weak_graph)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)

open private matrix_inverse_right from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

private theorem first_graph_value_unique
    {X : Submodule ℝ FirstJet} {tr : X →L[ℝ] Lp V 3 σ} (hX : actualTraceGraph X tr)
    (a b : X) (hValue : a.val.1 = b.val.1) : a = b := by
  have ha : a.val ∈ (X : Set FirstJet) := a.property
  have hb : b.val ∈ (X : Set FirstJet) := b.property
  rw [hX.1] at ha hb
  apply Subtype.ext
  refine Prod.ext hValue (funext fun i => ?_)
  have h₁ : weak a.val.1 (a.val.2 i) i := fun ψ hψ hC hS => ha ψ hψ hC hS i
  have h₂ : weak b.val.1 (b.val.2 i) i := fun ψ hψ hC hS => hb ψ hψ hC hS i
  rw [hValue] at h₁
  exact the_same_actual_first_weak_row_has_unique_derivative _ _ _ _ _ h₁ h₂

private theorem unitary_product_matrix (H U : SU2) :
    ((H * U : SU2) : Matrix2) = (H : Matrix2) * (U : Matrix2) := rfl

private theorem unitary_product_inverse_matrix (H U : SU2) :
    (((H * U)⁻¹ : SU2) : Matrix2) =
      (↑(U⁻¹ : SU2) : Matrix2) * (↑(H⁻¹ : SU2) : Matrix2) := by
  change (((H * U)⁻¹ : SU2) : Matrix2) = ((U⁻¹ * H⁻¹ : SU2) : Matrix2)
  rw [_root_.mul_inv_rev]

private theorem transformed_product_matrix
    (H U A P Q Hi Ui : Matrix2) (hU : U * Ui = 1) :
    H * (U * A * Ui - P * Ui) * Hi - Q * Hi =
      H * U * A * (Ui * Hi) - (Q * U + H * P) * (Ui * Hi) := by
  simp only [mul_sub, sub_mul, add_mul, mul_assoc]
  rw [← mul_assoc U Ui Hi, hU, one_mul]
  abel

theorem the_same_successive_weak_gauges_keep_their_actual_composition :
    ExpectedActualSuccessiveWeakGaugesKeepTheirComposition := by
  intro Y hY
  obtain ⟨m, _, _, hm, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨K, hK, hProduct⟩ :=
    the_same_bilinear_product_acts_on_the_actual_second_weak_graph Matrix2 Matrix2 Matrix2 Y Y Y hY hY hY
  obtain ⟨mul, hNorm, hRead⟩ := hProduct m
  let C := K * (‖m‖ + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBound (w v : Y) : ‖mul w v‖ ≤ C * ‖w‖ * ‖v‖ :=
    (hNorm w v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le)
        (norm_nonneg w)) (norm_nonneg v))
  have hValue (w v : Y) : (fun x : E4 => (mul w v).val.1 x) =ᵐ[μ]
      fun x => w.val.1 x * v.val.1 x :=
    (hRead w v).1.trans (Eventually.of_forall fun _ => hm _ _)
  have hFirst (w v : Y) (i : Fin 4) : (fun x : E4 => (mul w v).val.2.1 i x) =ᵐ[μ]
      fun x => w.val.2.1 i x * v.val.1 x + w.val.1 x * v.val.2.1 i x :=
    ((hRead w v).2.1 i).trans
      (Eventually.of_forall fun _ => congrArg₂ (· + ·) (hm _ _) (hm _ _))
  refine ⟨mul, C, hC, hBound, fun w v => ⟨hValue w v, hFirst w v, ?_⟩, ?_⟩
  · intro i j
    exact ((hRead w v).2.2 i j).trans (Eventually.of_forall fun _ =>
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (hm _ _) (hm _ _))
        (congrArg₂ (· + ·) (hm _ _) (hm _ _)))
  · intro X tr act hX hAct w v H U hH hU hWRead hVRead
    have hMulRead : (fun x : E4 => (mul w v).val.1 x) =ᵐ[μ]
        fun x => ((H x * U x : SU2) : Matrix2) := by
      filter_upwards [hValue w v, hWRead, hVRead] with x hx hw hv
      change w.val.1 x = (H x : Matrix2) at hw
      change v.val.1 x = (U x : Matrix2) at hv
      exact hx.trans ((congrArg₂ (· * ·) hw hv).trans (unitary_product_matrix (H x) (U x)).symm)
    refine ⟨hH.mul hU, hMulRead, ?_⟩
    intro a
    funext i
    apply first_graph_value_unique hX
    apply Lp.ext
    have hInner := hAct v U hVRead a
    have hOuter := hAct w H hWRead (act a v)
    have hCombined := hAct (mul w v) (fun x => H x * U x) hMulRead a
    filter_upwards [hInner, hOuter, hCombined, hFirst w v i, hWRead, hVRead]
      with x hI hO hM hP hw hv
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    change w.val.1 x = (H x : Matrix2) at hw
    change v.val.1 x = (U x : Matrix2) at hv
    change (mul w v).val.2.1 i x =
      w.val.2.1 i x * v.val.1 x + w.val.1 x * v.val.2.1 i x at hP
    have hReadInner := hI.2.1 i
    change matrixRead ((act a v i).val.1 x) =
      transformedValue (U x) ((a i).val.1 x) (v.val.2.1 i x) at hReadInner
    rw [hO.2.1 i, hM.2.1 i]
    change transformedValue (H x) ((act a v i).val.1 x) (w.val.2.1 i x) =
      transformedValue (H x * U x) ((a i).val.1 x) ((mul w v).val.2.1 i x)
    rw [hP, hw, hv]
    simp only [transformedValue, hReadInner, unitary_product_matrix, unitary_product_inverse_matrix]
    exact transformed_product_matrix _ _ _ _ _ _ _ (matrix_inverse_right (U x))

end KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeCompositionPreservesItsActualRows
