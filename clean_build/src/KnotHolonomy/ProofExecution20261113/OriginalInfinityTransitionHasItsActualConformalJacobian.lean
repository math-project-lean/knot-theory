import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive

noncomputable section
open Set Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian

open RoundS4CyclicGeometry (E4 normalRotate)
open S4StereographicTransitionPositive (transition jacobian)

def ExpectedActualInfinityTransitionHasItsSameConformalJacobian : Prop :=
  Function.Involutive transition ∧
  ContDiffOn ℝ ∞ transition {x : E4 | x ≠ 0} ∧
  (∀ θ : ℝ, ∀ x : E4, transition (normalRotate θ x) = normalRotate θ (transition x)) ∧
  (∀ x : E4, x ≠ 0 → transition x ≠ 0 ∧ ‖transition x‖ = ‖x‖⁻¹ ∧
    let D := fderiv ℝ transition x
    let scale := (‖x‖ ^ 2)⁻¹
    HasFDerivAt transition D x ∧
    (∀ v w : E4, ⟪D v, D w⟫_ℝ = scale ^ 2 * ⟪v, w⟫_ℝ) ∧
    (jacobian x)ᵀ * jacobian x = scale ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    (jacobian x).det = scale ^ 4 ∧ D.toLinearMap.det = scale ^ 4) ∧
  ∀ ρ : ℝ, 0 < ρ →
    transition '' {x : E4 | ρ < ‖x‖} = {y : E4 | y ≠ 0 ∧ ‖y‖ < ρ⁻¹}


open RoundS4CyclicGeometry (reflectFirst reflectionIsometry reflectFirst_normalRotate normalRotate_norm)
open S4StereographicTransitionPositive
  (actual_chart_transition transition_derivative_positive transition_full_value)

private theorem transition_norm_at_nonzero (x : E4) (hx : x ≠ 0) :
    ‖transition x‖ = ‖x‖⁻¹ := by
  rw [transition_full_value]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg ‖x‖)]
  change (‖x‖ ^ 2)⁻¹ * ‖reflectionIsometry x‖ = _
  rw [reflectionIsometry.norm_map]
  field_simp [norm_ne_zero_iff.mpr hx]

private theorem transition_involutive : Function.Involutive transition := by
  intro x
  by_cases hx : x = 0
  · simp [hx, transition]
  · exact (actual_chart_transition.2.2.2 x hx).2.2.2

private theorem transition_contDiffOn :
    ContDiffOn ℝ ∞ transition {x : E4 | x ≠ 0} := by
  have hcoef : ContDiffOn ℝ ∞ (fun x : E4 => (‖x‖ ^ 2)⁻¹) {x : E4 | x ≠ 0} :=
    (contDiff_norm_sq ℝ).contDiffOn.inv (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have href : ContDiff ℝ ∞ reflectFirst :=
    reflectionIsometry.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  rw [transition_full_value]
  exact hcoef.smul href.contDiffOn

private theorem transition_commutes_normalRotate (θ : ℝ) (x : E4) :
    transition (normalRotate θ x) = normalRotate θ (transition x) := by
  simp only [transition_full_value, normalRotate_norm, reflectFirst_normalRotate]
  ext i
  fin_cases i <;> simp [normalRotate, PiLp.smul_apply] <;> ring

private theorem transition_derivative_inner (x : E4) (hx : x ≠ 0) (v w : E4) :
    ⟪(fderiv ℝ transition x) v, (fderiv ℝ transition x) w⟫_ℝ =
      (‖x‖ ^ 2)⁻¹ ^ 2 * ⟪v, w⟫_ℝ := by
  simp only [(transition_derivative_positive x hx).2.1]
  change
    ⟪(‖x‖ ^ 2)⁻¹ • reflectionIsometry v -
        ((2 * ⟪x, v⟫_ℝ) / ‖x‖ ^ 4) • reflectionIsometry x,
      (‖x‖ ^ 2)⁻¹ • reflectionIsometry w -
        ((2 * ⟪x, w⟫_ℝ) / ‖x‖ ^ 4) • reflectionIsometry x⟫_ℝ = _
  -- The two mixed terms cancel the quadratic term of the rank-one correction.
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    reflectionIsometry.inner_map_map, real_inner_comm x v, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

private theorem transition_jacobian_gram (x : E4) (hx : x ≠ 0) :
    (jacobian x)ᵀ * jacobian x = (‖x‖ ^ 2)⁻¹ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  let b := S4StereographicMetric.basis
  calc
    ((jacobian x)ᵀ * jacobian x) i j =
        ⟪(fderiv ℝ transition x) (b i), (fderiv ℝ transition x) (b j)⟫_ℝ := by
      simp [Matrix.mul_apply, (transition_derivative_positive x hx).2.2.1, PiLp.inner_apply,
        RCLike.inner_apply, b, mul_comm]
    _ = (‖x‖ ^ 2)⁻¹ ^ 2 * ⟪b i, b j⟫_ℝ := transition_derivative_inner x hx _ _
    _ = ((‖x‖ ^ 2)⁻¹ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j := by
      have hb : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
        simpa only [b, S4StereographicMetric.basis, EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
      rw [hb]
      simp [Matrix.one_apply]

private theorem transition_exterior_image (ρ : ℝ) (hρ : 0 < ρ) :
    transition '' {x : E4 | ρ < ‖x‖} = {y : E4 | y ≠ 0 ∧ ‖y‖ < ρ⁻¹} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ρ < ‖x‖ at hx
    have hxpos : 0 < ‖x‖ := hρ.trans hx
    have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
    refine ⟨(actual_chart_transition.2.2.2 x hxne).2.2.1, ?_⟩
    rw [transition_norm_at_nonzero x hxne]
    exact (inv_lt_inv₀ hxpos hρ).2 hx
  · rintro ⟨hy, hynorm⟩
    refine ⟨transition y, ?_, transition_involutive y⟩
    change ρ < ‖transition y‖
    rw [transition_norm_at_nonzero y hy]
    have hi := (inv_lt_inv₀ (inv_pos.mpr hρ) (norm_pos_iff.mpr hy)).2 hynorm
    simpa only [inv_inv] using hi

theorem the_actual_infinity_transition_has_its_same_conformal_jacobian :
    ExpectedActualInfinityTransitionHasItsSameConformalJacobian := by
  refine ⟨transition_involutive, transition_contDiffOn, transition_commutes_normalRotate,
    ?_, transition_exterior_image⟩
  intro x hx
  have hder := transition_derivative_positive x hx
  have hdet : (jacobian x).det = (‖x‖ ^ 2)⁻¹ ^ 4 := by
    rw [hder.2.2.2.1, inv_pow, ← pow_mul]
  have hlinear :
      (fderiv ℝ transition x).toLinearMap.det = (‖x‖ ^ 2)⁻¹ ^ 4 := by
    rw [← LinearMap.det_toMatrix S4StereographicTransitionPositive.b]
    exact hdet
  exact ⟨(actual_chart_transition.2.2.2 x hx).2.2.1, transition_norm_at_nonzero x hx,
    hder.1, transition_derivative_inner x hx, transition_jacobian_gram x hx, hdet, hlinear⟩


end KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian
