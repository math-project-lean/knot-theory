import AD04ActualBoundarySeamCofinality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Reflect and dilate only the normal coordinate. -/
def normalDilation (b : ℝ) : E →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin 4 =>
      (if i = 0 then -b else 1) • ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearMap)

@[simp] theorem normalDilation_apply (b : ℝ) (x : E) (i : Fin 4) :
    normalDilation b x i = (if i = 0 then -b else 1) * x i := by
  rfl

@[simp] theorem normalDilation_apply_zero (b : ℝ) (x : E) :
    normalDilation b x 0 = -b * x 0 := by simp

theorem normalDilation_apply_ne_zero (b : ℝ) (x : E) {i : Fin 4} (hi : i ≠ 0) :
    normalDilation b x i = x i := by simp [hi]

theorem normalDilation_fixes_boundary (b : ℝ) (x : E) (hx : x 0 = 0) :
    normalDilation b x = x := by
  ext i
  by_cases hi : i = 0
  · simp [hi,hx]
  · simp [hi]

theorem normalDilation_norm_apply_le (b : ℝ) (hb : 1 ≤ b) (x : E) :
    ‖normalDilation b x‖ ≤ b * ‖x‖ := by
  have hb0 : 0 ≤ b := le_trans (by norm_num) hb
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb0 (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 0
  · simp [hi,mul_pow]
  · simp only [normalDilation_apply,if_neg hi,one_mul]
    have hbb : 1 ≤ b ^ 2 := one_le_pow₀ hb
    nlinarith [sq_nonneg (x i)]

theorem normalDilation_norm_le (b : ℝ) (hb : 1 ≤ b) :
    ‖normalDilation b‖ ≤ b := by
  exact ContinuousLinearMap.opNorm_le_bound _ (by linarith) (normalDilation_norm_apply_le b hb)

theorem normalDilation_basis (b : ℝ) (i : Fin 4) :
    normalDilation b (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      (if i = 0 then -b else 1) • (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  ext j
  simp only [normalDilation_apply,EuclideanSpace.basisFun_apply,PiLp.smul_apply,
    smul_eq_mul,EuclideanSpace.single_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij,Ne.symm hij]

#print axioms normalDilation_basis
#print axioms normalDilation_norm_apply_le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4
