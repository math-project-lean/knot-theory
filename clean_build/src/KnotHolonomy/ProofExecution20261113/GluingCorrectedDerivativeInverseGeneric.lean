import KnotHolonomy.ProofExecution20261113.GluingAugmentedGeneric
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open scoped Topology

universe u v w

namespace KnotHolonomy.ProofExecution20261113.GluingCorrectedDerivativeInverseGeneric

noncomputable def correctedDerivativeInverse
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : Y →L[ℝ] X) (D : X →L[ℝ] Y)
    (hunit : ‖-(J.comp D)‖ < 1) : Y →L[ℝ] X :=
  (↑((Units.oneSub (-(J.comp D)) hunit)⁻¹) : X →L[ℝ] X).comp J

noncomputable def correctedInverseExpression
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : Y →L[ℝ] X) (D : X →L[ℝ] Y) : Y →L[ℝ] X :=
  (Ring.inverse (ContinuousLinearMap.id ℝ X + J.comp D)).comp J

theorem gl_corrected_derivative_inverse
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (J : Y →L[ℝ] X) (D : X →L[ℝ] Y)
    (hLJ : ∀ y : Y, L (J y) = y) (hJL : ∀ x : X, J (L x) = x)
    (hsmall : ‖J.comp D‖ < 1)
    (hunit : ‖-(J.comp D)‖ < 1) :
    ∃ K : Y →L[ℝ] X,
      (∀ y : Y, (L + D) (K y) = y) ∧
      (∀ x : X, K ((L + D) x) = x) ∧
      ‖K‖ ≤ ‖J‖ / (1 - ‖J.comp D‖) ∧
      K = (↑((Units.oneSub (-(J.comp D)) hunit)⁻¹) : X →L[ℝ] X).comp J := by
  let U := Units.oneSub (-(J.comp D)) hunit
  let S : X →L[ℝ] X := ↑(U⁻¹)
  have hUS : (ContinuousLinearMap.id ℝ X + J.comp D).comp S = ContinuousLinearMap.id ℝ X := by
    have h := U.val_inv
    simpa [U, S, Units.oneSub, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h
  have hSU : S.comp (ContinuousLinearMap.id ℝ X + J.comp D) = ContinuousLinearMap.id ℝ X := by
    have h := U.inv_val
    simpa [U, S, Units.oneSub, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h
  have hnorm : ‖S‖ ≤ (1 - ‖J.comp D‖)⁻¹ := by
    have hg := tsum_geometric_le_of_norm_lt_one (-(J.comp D)) hunit
    have hi : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := by
      simpa only [ContinuousLinearMap.one_def] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X))
    change ‖∑' n : ℕ, (-(J.comp D)) ^ n‖ ≤ _ at hg
    change ‖∑' n : ℕ, (-(J.comp D)) ^ n‖ ≤ _
    rw [norm_neg] at hg
    linarith
  refine ⟨S.comp J, ?_, ?_, ?_, rfl⟩
  · intro y
    have h := congrArg (fun f : X →L[ℝ] X => f (J y)) hUS
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply] at h
    have h' := congrArg L h
    simpa only [add_apply, ContinuousLinearMap.comp_apply, map_add, hLJ] using h'
  · intro x
    have h := congrArg (fun f : X →L[ℝ] X => f x) hSU
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply] at h
    simpa only [add_apply, ContinuousLinearMap.comp_apply, map_add, hJL] using h
  · calc
      ‖S.comp J‖ ≤ ‖S‖ * ‖J‖ := S.opNorm_comp_le J
      _ ≤ (1 - ‖J.comp D‖)⁻¹ * ‖J‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖J‖ / (1 - ‖J.comp D‖) := by rw [div_eq_mul_inv, mul_comm]

theorem correctedInverseExpression_eq
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : Y →L[ℝ] X) (D : X →L[ℝ] Y)
    (hunit : ‖-(J.comp D)‖ < 1) :
    correctedInverseExpression J D = correctedDerivativeInverse J D hunit := by
  unfold correctedInverseExpression correctedDerivativeInverse
  have h := NormedRing.inverse_one_sub (-(J.comp D)) hunit
  simp only [sub_neg_eq_add, ContinuousLinearMap.one_def] at h
  rw [h]

theorem continuousAt_correctedInverseExpression
    {P : Type w} [TopologicalSpace P]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : P → Y →L[ℝ] X) (D : P → X →L[ℝ] Y) (p0 : P)
    (hJ : ContinuousAt J p0) (hD : ContinuousAt D p0)
    (hsmall : ‖(J p0).comp (D p0)‖ < 1) :
    ContinuousAt (fun p : P => correctedInverseExpression (J p) (D p)) p0 := by
  have hu : ‖-((J p0).comp (D p0))‖ < 1 := by simpa only [norm_neg] using hsmall
  let U := Units.oneSub (-((J p0).comp (D p0))) hu
  have hU : (↑U : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X + (J p0).comp (D p0) := by
    simp [U, Units.oneSub, ContinuousLinearMap.one_def]
  have hinv : ContinuousAt Ring.inverse (ContinuousLinearMap.id ℝ X + (J p0).comp (D p0)) := by
    rw [← hU]
    exact NormedRing.inverse_continuousAt U
  have hbase : ContinuousAt (fun p : P => ContinuousLinearMap.id ℝ X + (J p).comp (D p)) p0 :=
    continuousAt_const.add (hJ.clm_comp hD)
  have hinvcomp : ContinuousAt (fun p : P => Ring.inverse (ContinuousLinearMap.id ℝ X + (J p).comp (D p))) p0 :=
    ContinuousAt.comp' (f := fun p : P => ContinuousLinearMap.id ℝ X + (J p).comp (D p)) hinv hbase
  exact hinvcomp.clm_comp hJ

theorem continuous_correctedDerivativeInverse_smallFamily
    {P : Type w} [TopologicalSpace P]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : P → Y →L[ℝ] X) (D : P → X →L[ℝ] Y)
    (hJ : Continuous J) (hD : Continuous D)
    (hunit : ∀ p : {p : P // ‖(J p).comp (D p)‖ < 1},
      ‖-((J p.val).comp (D p.val))‖ < 1) :
    Continuous (fun p : {p : P // ‖(J p).comp (D p)‖ < 1} =>
      correctedDerivativeInverse (J p.val) (D p.val) (hunit p)) := by
  let S := {p : P // ‖(J p).comp (D p)‖ < 1}
  let Js : S → Y →L[ℝ] X := fun p => J p.val
  let Ds : S → X →L[ℝ] Y := fun p => D p.val
  have hj : Continuous Js := hJ.comp continuous_subtype_val
  have hd : Continuous Ds := hD.comp continuous_subtype_val
  have he : Continuous (fun p : S => correctedInverseExpression (Js p) (Ds p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact continuousAt_correctedInverseExpression Js Ds p hj.continuousAt hd.continuousAt p.property
  have heq : (fun p : S => correctedInverseExpression (Js p) (Ds p)) =
      (fun p : S => correctedDerivativeInverse (Js p) (Ds p) (hunit p)) := by
    funext p
    exact correctedInverseExpression_eq (Js p) (Ds p) (hunit p)
  rw [← heq]
  exact he

theorem corrected_inverse_data_values
    {X : Type u} {Y : Type v}
    [addX : NormedAddCommGroup X] [spaceX : NormedSpace ℝ X] [completeX : CompleteSpace X]
    [addY : NormedAddCommGroup Y] [spaceY : NormedSpace ℝ Y] [completeY : CompleteSpace Y] :
    (@correctedDerivativeInverse X Y addX spaceX completeX addY spaceY completeY =
      fun (J : Y →L[ℝ] X) (D : X →L[ℝ] Y)
        (hunit : ‖-(J.comp D)‖ < 1) =>
        (↑((Units.oneSub (-(J.comp D)) hunit)⁻¹) : X →L[ℝ] X).comp J) ∧
    (@correctedInverseExpression X Y addX spaceX completeX addY spaceY completeY =
      fun (J : Y →L[ℝ] X) (D : X →L[ℝ] Y) =>
        (Ring.inverse (ContinuousLinearMap.id ℝ X + J.comp D)).comp J) := by
  exact ⟨rfl, rfl⟩

end KnotHolonomy.ProofExecution20261113.GluingCorrectedDerivativeInverseGeneric
