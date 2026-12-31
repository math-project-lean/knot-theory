import KnotHolonomy.ProofExecution20261113.OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
import KnotHolonomy.ProofExecution20261113.OriginalTwoClassicalGaugesOfTheSameSamplesCancelThePhysicalRowsBeforeEstimation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
open private two_entry_product_estimate row_unitary_entrywise_bound from
  KnotHolonomy.ProofExecution20261113.OriginalTwoClassicalGaugesOfTheSameSamplesCancelThePhysicalRowsBeforeEstimation
set_option maxHeartbeats 72000000
set_option maxRecDepth 42000

namespace KnotHolonomy.ProofExecution20261113.OriginalEitherOrientedComparisonMakesTheActualGaugeRatioCauchyInTheOppositeFrame

universe u

-- The middle matrix need only be unitary. In particular there is no
-- special-unitary lift of the change of coordinates in this argument.
private theorem relative_unitary_identities
    (L D R : Matrix2)
    (hL : star L * L = 1 ∧ L * star L = 1)
    (hD : star D * D = 1 ∧ D * star D = 1)
    (hR : star R * R = 1 ∧ R * star R = 1) :
    let H := L * D * star R
    star H * H = 1 ∧ H * star H = 1 := by
  let P := L * D
  have hP₁ : star P * P = 1 := by
    calc
      star P * P = (star D * star L) * (L * D) := by
        unfold P
        rw [star_mul]
      _ = star D * ((star L * L) * D) := by simp only [mul_assoc]
      _ = 1 := by rw [hL.1, one_mul, hD.1]
  have hP₂ : P * star P = 1 := by
    calc
      P * star P = (L * D) * (star D * star L) := by
        unfold P
        rw [star_mul]
      _ = L * ((D * star D) * star L) := by simp only [mul_assoc]
      _ = 1 := by rw [hD.2, one_mul, hL.2]
  have hstar : star (P * star R) = R * star P := by
    rw [star_mul, star_star]
  constructor
  · calc
      star (P * star R) * (P * star R) =
          (R * star P) * (P * star R) := by rw [hstar]
      _ = R * ((star P * P) * star R) := by simp only [mul_assoc]
      _ = 1 := by rw [hP₁, one_mul, hR.2]
  · calc
      (P * star R) * star (P * star R) =
          (P * star R) * (R * star P) := by rw [hstar]
      _ = P * ((star R * R) * star P) := by simp only [mul_assoc]
      _ = 1 := by rw [hR.1, one_mul, hP₂]

-- The two estimates multiply the error on opposite sides. In the second
-- estimate the resulting difference is reversed before taking its norm.
private theorem recover_distance_from_either_product
    (X Y : Matrix2)
    (hX : X * star X = 1)
    (hY : star Y * Y = 1 ∧ Y * star Y = 1) :
    dist X Y ≤ 2 * ‖X * star Y - 1‖ ∧
    dist X Y ≤ 2 * ‖star X * Y - 1‖ := by
  have hXbound : ‖X‖ ≤ 1 := row_unitary_entrywise_bound hX
  have hYbound : ‖Y‖ ≤ 1 := row_unitary_entrywise_bound hY.2
  have forward : (X * star Y - 1) * Y = X - Y := by
    rw [sub_mul, mul_assoc, hY.1, mul_one, one_mul]
  have backward : X * (star X * Y - 1) = Y - X := by
    rw [mul_sub, ← mul_assoc, hX, one_mul, mul_one]
  constructor
  · calc
      dist X Y = ‖X - Y‖ := dist_eq_norm _ _
      _ = ‖(X * star Y - 1) * Y‖ := by rw [forward]
      _ ≤ 2 * ‖X * star Y - 1‖ * ‖Y‖ :=
        two_entry_product_estimate _ _
      _ ≤ 2 * ‖X * star Y - 1‖ * 1 :=
        mul_le_mul_of_nonneg_left hYbound
          (mul_nonneg zero_le_two (norm_nonneg _))
      _ = 2 * ‖X * star Y - 1‖ := mul_one _
  · calc
      dist X Y = dist Y X := dist_comm _ _
      _ = ‖Y - X‖ := dist_eq_norm _ _
      _ = ‖X * (star X * Y - 1)‖ := by rw [backward]
      _ ≤ 2 * ‖X‖ * ‖star X * Y - 1‖ :=
        two_entry_product_estimate _ _
      _ ≤ 2 * 1 * ‖star X * Y - 1‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hXbound zero_le_two) (norm_nonneg _)
      _ = 2 * ‖star X * Y - 1‖ := by rw [mul_one]

private theorem comparison_in_the_two_frames
    (L R : ℕ → Matrix2) (D : Matrix2)
    (hL : ∀ n, star (L n) * L n = 1 ∧ L n * star (L n) = 1)
    (hR : ∀ n, star (R n) * R n = 1 ∧ R n * star (R n) = 1)
    (hD : star D * D = 1 ∧ D * star D = 1)
    (hclose :
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
       ‖L m * (D * (star (R m) * R n) * star D) * star (L n) - 1‖ < ε) ∨
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
       ‖R m * (star D * (star (L m) * L n) * D) * star (R n) - 1‖ < ε)) :
    CauchySeq (fun n => L n * D * star (R n)) := by
  let H : ℕ → Matrix2 := fun n => L n * D * star (R n)
  have hH (n : ℕ) :
      star (H n) * H n = 1 ∧ H n * star (H n) = 1 :=
    relative_unitary_identities (L n) D (R n) (hL n) hD (hR n)
  have hstar (n : ℕ) :
      star (H n) = R n * (star D * star (L n)) := by
    unfold H
    rw [star_mul, star_star, star_mul]
  have left (m n : ℕ) :
      H m * star (H n) =
        L m * (D * (star (R m) * R n) * star D) * star (L n) := by
    rw [hstar]
    simp only [H, mul_assoc]
  have right (m n : ℕ) :
      star (H m) * H n =
        R m * (star D * (star (L m) * L n) * D) * star (R n) := by
    rw [hstar]
    simp only [H, mul_assoc]
  change CauchySeq H
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have small (r : ℝ) (hr : r < ε / 2) : 2 * r < ε := by
    calc
      2 * r < 2 * (ε / 2) := mul_lt_mul_of_pos_left hr zero_lt_two
      _ = ε := by ring
  rcases hclose with h | h
  · obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hmn : ‖H m * star (H n) - 1‖ < ε / 2 := by
      rw [left m n]
      exact hN m hm n hn
    exact lt_of_le_of_lt
      (recover_distance_from_either_product (H m) (H n) (hH m).2 (hH n)).1
      (small _ hmn)
  · obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hmn : ‖star (H m) * H n - 1‖ < ε / 2 := by
      rw [right m n]
      exact hN m hm n hn
    exact lt_of_le_of_lt
      (recover_distance_from_either_product (H m) (H n) (hH m).2 (hH n)).2
      (small _ hmn)

-- The cancellation occurs before passing to the limit. No convergence
-- or unitarity is assumed for the sequence Q by itself.
private theorem tail_product_in_the_new_frame
    (L R : ℕ → Matrix2) (D : Matrix2)
    (hR : ∀ n, star (R n) * R n = 1)
    (hH : CauchySeq (fun n => L n * D * star (R n)))
    (d : ℕ) (Q : ℕ → Matrix2)
    (hQ : CauchySeq (fun n => R (d + n) * star (Q n))) :
    CauchySeq (fun n => L (d + n) * star (D * Q n * star D)) := by
  let H : ℕ → Matrix2 := fun n => L n * D * star (R n)
  let S : ℕ → Matrix2 := fun n => R (d + n) * star (Q n)
  have cancel (n : ℕ) :
      H (d + n) * S n = L (d + n) * D * star (Q n) := by
    calc
      H (d + n) * S n =
          (L (d + n) * D) *
            ((star (R (d + n)) * R (d + n)) * star (Q n)) := by
        simp only [H, S, mul_assoc]
      _ = L (d + n) * D * star (Q n) := by
        rw [hR, one_mul]
  have identity :
      (fun n => L (d + n) * star (D * Q n * star D)) =
        fun n => H (d + n) * S n * star D := by
    funext n
    rw [cancel n]
    simp only [star_mul, star_star, mul_assoc]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (show CauchySeq H from hH)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (show CauchySeq S from hQ)
  have hshift : Tendsto (fun n : ℕ => d + n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    exact le_trans hn (Nat.le_add_left n d)
  have htail : Tendsto (fun n => H (d + n)) atTop (𝓝 x) :=
    hx.comp hshift
  have hfixed :
      Tendsto (fun _ : ℕ => star D) atTop (𝓝 (star D)) :=
    tendsto_const_nhds
  have hresult :
      Tendsto (fun n => H (d + n) * S n * star D)
        atTop (𝓝 (x * y * star D)) :=
    (htail.mul hy).mul hfixed
  rw [identity]
  exact hresult.cauchySeq

theorem either_oriented_overlap_bound_transfers_the_tail_gauge_ratio_to_the_actual_fixed_reading :
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model) (U Y : ℕ → SU2),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let D := op.symm (B.symm.trans A).toContinuousLinearEquiv.toContinuousLinearMap
    let L := fun n => (U n : Matrix2)
    let R := fun n => (Y n : Matrix2)
    ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
       ‖L m * (D * (star (R m) * R n) * star D) * star (L n) - 1‖ < ε) ∨
     (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
       ‖R m * (star D * (star (L m) * L n) * D) * star (R n) - 1‖ < ε)) →
    ∀ (d : ℕ) (Q : ℕ → Matrix2) (g : ℕ → W ≃L[ℂ] W),
      (∀ n w, op (Q n) (B w) = B (g n w)) →
      CauchySeq (fun n => R (d + n) * star (Q n)) →
      ∃ M : ℕ → Matrix2, (∀ n w, op (M n) (A w) = A (g n w)) ∧
        CauchySeq (fun n => L (d + n) * star (M n)) := by
  intro W instW instInner A B U Y op D L R hclose d Q g hQ htail
  let F := B.symm.trans A
  have hF (w : W) : F (B w) = A w := by
    change A (B.symm (B w)) = A w
    rw [B.symm_apply_apply]
  obtain ⟨hleft, hright, _, _, σ, T, Φ, _, hformula, haction, _⟩ :=
    each_unitary_identification_transports_the_actual_adjoint_matrix_and_all_special_unitary_values F
  have hD : star D * D = 1 ∧ D * star D = 1 :=
    ⟨hleft, hright⟩
  have hL (n : ℕ) :
      star (L n) * L n = 1 ∧ L n * star (L n) = 1 :=
    (U n).property.1
  have hR (n : ℕ) :
      star (R n) * R n = 1 ∧ R n * star (R n) = 1 :=
    (Y n).property.1
  have hcomparison : CauchySeq (fun n => L n * D * star (R n)) :=
    comparison_in_the_two_frames L R D hL hR hD hclose
  let M : ℕ → Matrix2 := fun n => D * Q n * star D
  have hM (n : ℕ) : M n = T (Q n) :=
    (hformula (Q n)).symm
  refine ⟨M, ?_, ?_⟩
  · intro n w
    calc
      op (M n) (A w) = op (T (Q n)) (F (B w)) := by
        rw [hM, hF]
      _ = F (op (Q n) (B w)) := haction (Q n) (B w)
      _ = F (B (g n w)) := by rw [hQ n w]
      _ = A (g n w) := hF (g n w)
  · exact tail_product_in_the_new_frame L R D (fun n => (hR n).1)
      hcomparison d Q htail

end KnotHolonomy.ProofExecution20261113.OriginalEitherOrientedComparisonMakesTheActualGaugeRatioCauchyInTheOppositeFrame
