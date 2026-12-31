import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
noncomputable section
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive

abbrev E4 := RoundS4CyclicGeometry.E4
abbrev b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def transition : E4 → E4 := fun x => (‖x‖ ^ 2)⁻¹ • RoundS4CyclicGeometry.reflectFirst x

def jacobian : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  LinearMap.toMatrix b b (fderiv ℝ transition x).toLinearMap

theorem transition_full_value : transition =
    (fun x : E4 => (‖x‖ ^ 2)⁻¹ • RoundS4CyclicGeometry.reflectFirst x) := rfl

theorem jacobian_full_value : jacobian =
    (fun x : E4 => LinearMap.toMatrix b b (fderiv ℝ transition x).toLinearMap) := rfl

private theorem reflection_eq : RoundS4CyclicGeometry.reflectFirst =
    S4StereographicMetric.reflection := by
  funext x
  ext i
  fin_cases i <;> simp [RoundS4CyclicGeometry.reflectFirst, S4StereographicMetric.reflection]

private theorem zero_chart_eq : RoundS4CyclicGeometry.chartZero =
    S4StereographicMetric.sphereMap false := by
  funext x
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [RoundS4CyclicGeometry.chartZero, RoundS4CyclicGeometry.chartZeroAmbient,
      S4StereographicMetric.sphereMap, S4StereographicMetric.sigma,
      S4StereographicMetric.sigmaZero, S4StereographicMetric.denominator]
  · change RoundS4CyclicGeometry.chartZeroAmbient x (Fin.succ j) =
      2 * x j / (1 + ‖x‖ ^ 2)
    fin_cases j <;> simp [RoundS4CyclicGeometry.chartZeroAmbient]

private theorem infinity_chart_eq : RoundS4CyclicGeometry.chartInfinity =
    S4StereographicMetric.sphereMap true := by
  funext x
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [RoundS4CyclicGeometry.chartInfinity, RoundS4CyclicGeometry.chartInfinityAmbient,
      S4StereographicMetric.sphereMap, S4StereographicMetric.sigma,
      S4StereographicMetric.sigmaInfinity, S4StereographicMetric.denominator]
  · change RoundS4CyclicGeometry.chartInfinityAmbient x (Fin.succ j) =
      2 * S4StereographicMetric.reflection x j / (1 + ‖x‖ ^ 2)
    fin_cases j <;> simp [RoundS4CyclicGeometry.chartInfinityAmbient,
      S4StereographicMetric.reflection] <;> ring

private theorem transition_ne_zero (x : E4) (hx : x ≠ 0) : transition x ≠ 0 := by
  have hq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hr : RoundS4CyclicGeometry.reflectFirst x ≠ 0 := by
    intro h
    have hn : ‖RoundS4CyclicGeometry.reflectFirst x‖ = ‖x‖ :=
      RoundS4CyclicGeometry.reflectionIsometry.norm_map x
    rw [h, norm_zero] at hn
    exact hx (norm_eq_zero.mp hn.symm)
  exact smul_ne_zero (inv_ne_zero hq) hr

private theorem transition_involution (x : E4) (hx : x ≠ 0) :
    transition (transition x) = x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hr : ‖RoundS4CyclicGeometry.reflectFirst x‖ = ‖x‖ :=
    RoundS4CyclicGeometry.reflectionIsometry.norm_map x
  have ht : ‖transition x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    simp only [transition, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (sq_nonneg ‖x‖), hr]
    field_simp
  change (‖transition x‖ ^ 2)⁻¹ •
    RoundS4CyclicGeometry.reflectFirst (transition x) = x
  rw [ht, inv_inv]
  ext i
  fin_cases i <;>
    simp [transition, RoundS4CyclicGeometry.reflectFirst] <;>
    field_simp <;> ring

theorem actual_chart_transition :
    (RoundS4CyclicGeometry.chartZero = S4StereographicMetric.sphereMap false) ∧
    (RoundS4CyclicGeometry.chartInfinity = S4StereographicMetric.sphereMap true) ∧
    (RoundS4CyclicGeometry.reflectFirst = S4StereographicMetric.reflection) ∧
    ∀ x : E4, x ≠ 0 →
      RoundS4CyclicGeometry.chartInfinityOPH (RoundS4CyclicGeometry.chartZero x) = transition x ∧
      RoundS4CyclicGeometry.chartZeroOPH (RoundS4CyclicGeometry.chartInfinity x) = transition x ∧
      transition x ≠ 0 ∧ transition (transition x) = x := by
  refine ⟨zero_chart_eq, infinity_chart_eq, reflection_eq, ?_⟩
  intro x hx
  have ht := transition_involution x hx
  have hne := transition_ne_zero x hx
  refine ⟨?_, ?_, hne, ht⟩
  · rw [← RoundS4CyclicGeometry.chart_overlap x hx]
    exact RoundS4CyclicGeometry.chartInfinity_inverse (transition x)
  · have ho := RoundS4CyclicGeometry.chart_overlap (transition x) hne
    have hc : RoundS4CyclicGeometry.chartInfinity x =
        RoundS4CyclicGeometry.chartZero (transition x) := by
      calc
        _ = RoundS4CyclicGeometry.chartInfinity (transition (transition x)) :=
          congrArg RoundS4CyclicGeometry.chartInfinity ht.symm
        _ = _ := ho
    rw [hc]
    exact RoundS4CyclicGeometry.chartZero_inverse (transition x)

private theorem transition_has_derivative (x : E4) (hx : x ≠ 0) :
    HasFDerivAt transition (fderiv ℝ transition x) x ∧
    ∀ v : E4, (fderiv ℝ transition x) v =
      (‖x‖ ^ 2)⁻¹ • RoundS4CyclicGeometry.reflectFirst v -
      ((2 * ⟪x, v⟫_ℝ) / (‖x‖ ^ 4)) • RoundS4CyclicGeometry.reflectFirst x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hn
  let H : E4 →L[ℝ] ℝ := 2 • innerSL ℝ x
  have hQ : HasFDerivAt (fun z : E4 => ‖z‖ ^ 2) H x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  let I : E4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (-(‖x‖ ^ 2)⁻¹ ^ 2)).comp H
  have hInv : HasFDerivAt (fun z : E4 => (‖z‖ ^ 2)⁻¹) I x := by
    simpa [I, Function.comp_def] using (hasFDerivAt_inv hq).comp x hQ
  let R : E4 →L[ℝ] E4 :=
    RoundS4CyclicGeometry.reflectionIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  have hR : HasFDerivAt RoundS4CyclicGeometry.reflectFirst R x := by
    exact R.hasFDerivAt
  let A : E4 →L[ℝ] E4 := (‖x‖ ^ 2)⁻¹ • R + I.smulRight (RoundS4CyclicGeometry.reflectFirst x)
  have hA : HasFDerivAt transition A x := by
    change HasFDerivAt ((fun z : E4 => (‖z‖ ^ 2)⁻¹) •
      RoundS4CyclicGeometry.reflectFirst) A x
    exact hInv.smul hR
  refine ⟨by simpa [hA.fderiv] using hA, ?_⟩
  intro v
  rw [hA.fderiv]
  simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, I, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, H, innerSL_apply_apply]
  simp only [R, RoundS4CyclicGeometry.reflectionIsometry,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  field_simp
  ring

private theorem jacobian_entries (x : E4) (i j : Fin 4) :
    jacobian x i j = (fderiv ℝ transition x) (S4StereographicMetric.basis j) i := by
  simp [jacobian, LinearMap.toMatrix_apply, b, S4StereographicMetric.basis,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

set_option backward.isDefEq.respectTransparency false in
private theorem jacobian_det (x : E4) (hx : x ≠ 0) :
    Matrix.det (jacobian x) = (‖x‖ ^ 8)⁻¹ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring
  let d : Fin 4 → ℝ := fun i => if i = 0 then -1 else 1
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  let u : Fin 4 → ℝ := fun i => (-2 / ‖x‖ ^ 2) * x i
  let v : Fin 4 → ℝ := fun i => x i
  let R : Matrix (Fin 4) (Fin 4) ℝ :=
    1 + Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v
  have hD : Matrix.det D = -1 := by
    simp [D, d, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hR : Matrix.det R = -1 := by
    change Matrix.det (1 + Matrix.replicateCol (Fin 1) u *
      Matrix.replicateRow (Fin 1) v) = -1
    calc
      _ = 1 + v ⬝ᵥ u := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) u v
      _ = -1 := by
        simp [dotProduct, u, v, Fin.sum_univ_succ]
        field_simp
        nlinarith [hnorm]
  have hmatrix : jacobian x = (‖x‖ ^ 2)⁻¹ • (D * R) := by
    ext i j
    rw [jacobian_entries, (transition_has_derivative x hx).2]
    fin_cases i <;> fin_cases j <;>
      simp [D, d, R, u, v, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Fin.sum_univ_succ, RoundS4CyclicGeometry.reflectFirst,
        S4StereographicMetric.basis, PiLp.inner_apply] <;>
      field_simp <;> ring
  rw [hmatrix, Matrix.det_smul, Matrix.det_mul, hD, hR]
  norm_num
  field_simp

/- Candidate only: no declaration in this file has yet been elaborated or kernel checked.
   In particular the rank-one matrix coefficient normalization is unverified. -/
theorem transition_derivative_positive :
    ∀ x : E4, x ≠ 0 →
      HasFDerivAt transition (fderiv ℝ transition x) x ∧
      (∀ v : E4, (fderiv ℝ transition x) v =
        (‖x‖ ^ 2)⁻¹ • RoundS4CyclicGeometry.reflectFirst v -
        ((2 * ⟪x, v⟫_ℝ) / (‖x‖ ^ 4)) • RoundS4CyclicGeometry.reflectFirst x) ∧
      (∀ i j : Fin 4, jacobian x i j =
        (fderiv ℝ transition x) (S4StereographicMetric.basis j) i) ∧
      Matrix.det (jacobian x) = (‖x‖ ^ 8)⁻¹ ∧
      0 < Matrix.det (jacobian x) := by
  intro x hx
  refine ⟨(transition_has_derivative x hx).1, (transition_has_derivative x hx).2,
    jacobian_entries x, ?_, ?_⟩
  · exact jacobian_det x hx
  · rw [jacobian_det x hx]
    positivity

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_TRANSITION:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
