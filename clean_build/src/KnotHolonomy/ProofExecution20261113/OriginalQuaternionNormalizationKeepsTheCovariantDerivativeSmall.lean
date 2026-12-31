import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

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

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall

private def unitPart (q : Quaternion ℝ) : Quaternion ℝ := ‖q‖⁻¹ • q

private def tangential (p x : Quaternion ℝ) : Quaternion ℝ := x - ⟪p, x⟫_ℝ • p

private def differential (q h : Quaternion ℝ) : Quaternion ℝ :=
  ‖q‖⁻¹ • tangential (unitPart q) h

private theorem unit_norm (q : Quaternion ℝ) (hq : q ≠ 0) :
    ‖unitPart q‖ = 1 := by
  rw [unitPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)

private theorem recover (q : Quaternion ℝ) (hq : q ≠ 0) :
    ‖q‖ • unitPart q = q := by
  rw [unitPart, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]

private theorem nearby (q : Quaternion ℝ) (hq : q ≠ 0) (g : Quaternion ℝ)
    (hg : ‖g‖ = 1) : ‖unitPart q - g‖ ≤ 2 * ‖q - g‖ := by
  have e : unitPart q - q = (1 - ‖q‖) • unitPart q := by
    rw [sub_smul, one_smul, recover q hq]
  have hd : ‖unitPart q - q‖ ≤ ‖q - g‖ := by
    rw [e, norm_smul, unit_norm q hq, mul_one, Real.norm_eq_abs, abs_sub_comm]
    simpa only [hg] using abs_norm_sub_norm_le q g
  calc
    ‖unitPart q - g‖ = ‖(unitPart q - q) + (q - g)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖unitPart q - q‖ + ‖q - g‖ := norm_add_le _ _
    _ ≤ 2 * ‖q - g‖ := by linarith only [hd]

private theorem perpendicular (p x : Quaternion ℝ) (hp : ‖p‖ = 1) :
    ⟪p, tangential p x⟫_ℝ = 0 := by
  rw [tangential, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_self]

private theorem projection_identity (p x : Quaternion ℝ) (hp : ‖p‖ = 1) :
    ‖tangential p x‖ ^ 2 + ⟪p, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  rw [tangential, norm_sub_sq_real, real_inner_smul_right, real_inner_comm p x,
    norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private theorem projection_bound (p x : Quaternion ℝ) (hp : ‖p‖ = 1) :
    ‖tangential p x‖ ≤ ‖x‖ := by
  nlinarith [projection_identity p x hp, sq_nonneg ⟪p, x⟫_ℝ, norm_nonneg x]

private theorem derivative_bound (q x : Quaternion ℝ) (hq : q ≠ 0) :
    ‖differential q x‖ ≤ ‖q‖⁻¹ * ‖x‖ := by
  rw [differential, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q))]
  exact mul_le_mul_of_nonneg_left (projection_bound _ _ (unit_norm q hq)) (by positivity)

private theorem twice_bound (q x : Quaternion ℝ) (hq : q ≠ 0)
    (hl : 1 / 2 ≤ ‖q‖) : ‖differential q x‖ ≤ 2 * ‖x‖ := by
  have hn := norm_pos_iff.mpr hq
  have hi : ‖q‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hn]
    linarith only [hl]
  exact (derivative_bound q x hq).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg x))

private theorem radius_derivative (f : ℝ → Quaternion ℝ) (t : ℝ)
    (h : Quaternion ℝ) (hf : HasDerivAt f h t) (hq : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) ⟪unitPart (f t), h⟫_ℝ t := by
  have hn := norm_pos_iff.mpr hq
  have hs : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero _ hn.ne'
  have hd := hf.norm_sq.sqrt hs
  have e (s : ℝ) : Real.sqrt (‖f s‖ ^ 2) = ‖f s‖ :=
    Real.sqrt_sq (norm_nonneg _)
  simp only [e] at hd
  have ec : ⟪unitPart (f t), h⟫_ℝ = 2 * ⟪f t, h⟫_ℝ / (2 * ‖f t‖) := by
    rw [unitPart, real_inner_smul_left]
    field_simp
  rw [ec]
  exact hd

private theorem differential_product (q h : Quaternion ℝ) :
    differential q h =
      ‖q‖⁻¹ • h + (-⟪unitPart q, h⟫_ℝ / ‖q‖ ^ 2) • q := by
  let c := ⟪unitPart q, h⟫_ℝ
  have e : -(‖q‖⁻¹ * (c * ‖q‖⁻¹)) = -c / ‖q‖ ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  change ‖q‖⁻¹ • (h - c • (‖q‖⁻¹ • q)) = ‖q‖⁻¹ • h + (-c / ‖q‖ ^ 2) • q
  rw [smul_sub, smul_smul c, smul_smul, sub_eq_add_neg, ← neg_smul, e]

private theorem normalization_derivative (f : ℝ → Quaternion ℝ) (t : ℝ)
    (h : Quaternion ℝ) (hf : HasDerivAt f h t) (hq : f t ≠ 0) :
    HasDerivAt (fun s => unitPart (f s)) (differential (f t) h) t := by
  have hnorm := radius_derivative f t h hf hq
  have hi := hnorm.inv (norm_ne_zero_iff.mpr hq)
  rw [differential_product]
  exact hi.smul hf

private theorem compatible (b a q h : Quaternion ℝ)
    (hr : ⟪q, h + b * q - q * a⟫_ℝ = ⟪q, h⟫_ℝ) :
    differential q h + b * unitPart q - unitPart q * a =
      differential q (h + b * q - q * a) := by
  have e : ⟪unitPart q, h + b * q - q * a⟫_ℝ = ⟪unitPart q, h⟫_ℝ := by
    rw [unitPart, real_inner_smul_left, real_inner_smul_left, hr]
  unfold differential tangential
  rw [e]
  simp only [unitPart, smul_sub, smul_add, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc]
  abel

private theorem inverse_cube (q v : Quaternion ℝ) :
    differential q v =
      ‖q‖⁻¹ • v - ((1 / 2 : ℝ) * (‖q‖⁻¹) ^ 3 * (2 * ⟪q, v⟫_ℝ)) • q := by
  have e : ‖q‖⁻¹ * ((‖q‖⁻¹ * ⟪q, v⟫_ℝ) * ‖q‖⁻¹) =
      (1 / 2 : ℝ) * (‖q‖⁻¹) ^ 3 * (2 * ⟪q, v⟫_ℝ) := by ring
  rw [differential, tangential, unitPart, real_inner_smul_left, smul_sub,
    smul_smul (‖q‖⁻¹ * ⟪q, v⟫_ℝ), smul_smul, e]

private theorem normal_action (u v q : Quaternion ℝ)
    (hn : ‖u * q * v‖ = ‖q‖) :
    unitPart (u * q * v) = u * unitPart q * v := by
  rw [unitPart, hn, unitPart, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

private theorem differential_action (u v q h : Quaternion ℝ)
    (hn : ‖u * q * v‖ = ‖q‖)
    (hi : ⟪u * unitPart q * v, u * h * v⟫_ℝ = ⟪unitPart q, h⟫_ℝ) :
    differential (u * q * v) (u * h * v) = u * differential q h * v := by
  rw [differential, differential, hn, normal_action u v q hn, tangential, hi, tangential]
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

theorem quaternion_normalization_keeps_the_covariant_derivative_small :
  ∀ B A : Matrix2, B ∈ su2 → A ∈ su2 →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    let N := fun q : Quaternion ℝ => ‖q‖⁻¹ • q
    let dN := fun q h : Quaternion ℝ => ‖q‖⁻¹ • (h - ⟪N q, h⟫_ℝ • N q)
    (∀ g j : SU2, ∀ q h : Quaternion ℝ,
      let T := fun x => ψ g.val * x * ψ (j⁻¹ : SU2).val
      N (T q) = T (N q) ∧ dN (T q) (T h) = T (dN q h) ∧
      ρ (N (T q)) = g.val * ρ (N q) * (j⁻¹ : SU2).val) ∧
    (∀ q : Quaternion ℝ, q ≠ 0 →
      let p := N q
      ‖p‖ = 1 ∧ ρ p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (ρ p).det = 1 ∧ ρ p = ‖q‖⁻¹ • ρ q ∧
      (∀ g : Quaternion ℝ, ‖g‖ = 1 → ‖p - g‖ ≤ 2 * ‖q - g‖) ∧
      (∀ g : SU2, ‖p - ψ g.val‖ ≤ 2 * ‖q - ψ g.val‖) ∧
      (∀ (f : ℝ → Quaternion ℝ) (t : ℝ) (h : Quaternion ℝ),
        f t = q → HasDerivAt f h t →
        HasDerivAt (fun s => ‖f s‖) ⟪p, h⟫_ℝ t ∧
        HasDerivAt (fun s => N (f s)) (dN q h) t) ∧
      (∀ h : Quaternion ℝ,
        let D := fun x y : Quaternion ℝ => y + ψ B * x - x * ψ A
        let v := D q h
        let w := D p (dN q h)
        ρ w = ρ (dN q h) + B * ρ p - ρ p * A ∧
        w = ‖q‖⁻¹ • (v - ⟪p, v⟫_ℝ • p) ∧
        w = ‖q‖⁻¹ • v - ((1 / 2 : ℝ) * (‖q‖⁻¹) ^ 3 * (2 * ⟪q, v⟫_ℝ)) • q ∧
        ⟪p, w⟫_ℝ = 0 ∧
        ‖w‖ ≤ ‖q‖⁻¹ * ‖v‖ ∧ (1 / 2 ≤ ‖q‖ → ‖w‖ ≤ 2 * ‖v‖))) := by
  intro B A hB hA
  obtain ⟨ρ, ψ, he, hr, _, _, _, hn, _, hg, hT, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames B A hB hA
  refine ⟨ρ, ψ, he, hr, ?_, ?_⟩
  · intro g j q h
    have hnorm := (hT g j q h).2.1
    have hinner := (hT g j (unitPart q) h).2.2.2
    have en := normal_action (ψ g.val) (ψ (j⁻¹ : SU2).val) q hnorm
    refine ⟨en, differential_action _ _ q h hnorm hinner, ?_⟩
    exact (congrArg ρ en).trans (hT g j (unitPart q) h).1
  · intro q hq
    have hp := unit_norm q hq
    refine ⟨hp, (hn _).2.2.2.mpr hp, ?_, map_smul ρ ‖q‖⁻¹ q, nearby q hq,
      fun g => nearby q hq _ (hg g).2.1, ?_, ?_⟩
    · change (ρ (unitPart q)).det = 1
      rw [(hn _).2.1, hp, one_pow, Complex.ofReal_one]
    · intro f t h heq hf
      subst q
      exact ⟨radius_derivative f t h hf hq, normalization_derivative f t h hf hq⟩
    · intro h
      have hd := hD
      let v := h + ψ B * q - q * ψ A
      let w := differential q h + ψ B * unitPart q - unitPart q * ψ A
      have ew : w = differential q v := compatible _ _ _ _ (hd.2.1 q h)
      refine ⟨hd.1 (unitPart q) (differential q h), ew, ew.trans (inverse_cube q v),
        ?_, ?_, ?_⟩
      · change ⟪unitPart q, w⟫_ℝ = 0
        rw [ew, differential, real_inner_smul_right, perpendicular _ _ hp, mul_zero]
      · change ‖w‖ ≤ ‖q‖⁻¹ * ‖v‖
        rw [ew]
        exact derivative_bound q v hq
      · change 1 / 2 ≤ ‖q‖ → ‖w‖ ≤ 2 * ‖v‖
        rw [ew]
        exact twice_bound q v hq

private theorem checkedExpected :
  ∀ B A : Matrix2, B ∈ su2 → A ∈ su2 →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    let N := fun q : Quaternion ℝ => ‖q‖⁻¹ • q
    let dN := fun q h : Quaternion ℝ => ‖q‖⁻¹ • (h - ⟪N q, h⟫_ℝ • N q)
    (∀ g j : SU2, ∀ q h : Quaternion ℝ,
      let T := fun x => ψ g.val * x * ψ (j⁻¹ : SU2).val
      N (T q) = T (N q) ∧ dN (T q) (T h) = T (dN q h) ∧
      ρ (N (T q)) = g.val * ρ (N q) * (j⁻¹ : SU2).val) ∧
    (∀ q : Quaternion ℝ, q ≠ 0 →
      let p := N q
      ‖p‖ = 1 ∧ ρ p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (ρ p).det = 1 ∧ ρ p = ‖q‖⁻¹ • ρ q ∧
      (∀ g : Quaternion ℝ, ‖g‖ = 1 → ‖p - g‖ ≤ 2 * ‖q - g‖) ∧
      (∀ g : SU2, ‖p - ψ g.val‖ ≤ 2 * ‖q - ψ g.val‖) ∧
      (∀ (f : ℝ → Quaternion ℝ) (t : ℝ) (h : Quaternion ℝ),
        f t = q → HasDerivAt f h t →
        HasDerivAt (fun s => ‖f s‖) ⟪p, h⟫_ℝ t ∧
        HasDerivAt (fun s => N (f s)) (dN q h) t) ∧
      (∀ h : Quaternion ℝ,
        let D := fun x y : Quaternion ℝ => y + ψ B * x - x * ψ A
        let v := D q h
        let w := D p (dN q h)
        ρ w = ρ (dN q h) + B * ρ p - ρ p * A ∧
        w = ‖q‖⁻¹ • (v - ⟪p, v⟫_ℝ • p) ∧
        w = ‖q‖⁻¹ • v - ((1 / 2 : ℝ) * (‖q‖⁻¹) ^ 3 * (2 * ⟪q, v⟫_ℝ)) • q ∧
        ⟪p, w⟫_ℝ = 0 ∧
        ‖w‖ ≤ ‖q‖⁻¹ * ‖v‖ ∧ (1 / 2 ≤ ‖q‖ → ‖w‖ ≤ 2 * ‖v‖))) := quaternion_normalization_keeps_the_covariant_derivative_small

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall
