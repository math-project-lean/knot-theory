import P026HodgeTensorPort

/-! Pointwise Hodge in degrees zero and one, in the same positively
oriented coordinate basis. Degree-three coefficients use the oriented
contraction basis (ι_e0 vol, ..., ι_e3 vol), so their pullback is det(R) R⁻¹. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def matrixApply (R : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → V) : Fin 4 → V :=
  fun i => ∑ j, R i j • c j

theorem matrixApply_mul (R Q : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → V) :
    matrixApply (R * Q) c = matrixApply R (matrixApply Q c) := by
  funext i
  simp only [matrixApply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem matrixApply_smul (R : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) (c : Fin 4 → V) :
    matrixApply R (t • c) = t • matrixApply R c := by
  funext i
  simp only [matrixApply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

theorem matrixApply_map (e : V →L[ℝ] W) (R : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → V) :
    matrixApply R (fun i => e (c i)) = fun i => e (matrixApply R c i) := by
  funext i
  simp only [matrixApply, map_sum, map_smul]

def oneFormPullback (R : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → V) : Fin 4 → V :=
  matrixApply R.transpose c

def threeFormPullback (R : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → V) : Fin 4 → V :=
  R.det • matrixApply R⁻¹ c

def zeroHodge (G : Matrix (Fin 4) (Fin 4) ℝ) (a : V) : V :=
  Real.sqrt G.det • a

def oneHodge (G : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → V) : Fin 4 → V :=
  Real.sqrt G.det • matrixApply G⁻¹ c

theorem gram_sqrt_pullback (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : 0 < R.det) (hG : R.transpose * H * R = G) :
    Real.sqrt G.det = R.det * Real.sqrt H.det := by
  have hd : G.det = R.det ^ 2 * H.det := by
    rw [← hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hR]

theorem gram_inverse_pullback (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : 0 < R.det) (hG : R.transpose * H * R = G) :
    R⁻¹ * H⁻¹ = G⁻¹ * R.transpose := by
  have htunit : IsUnit R.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt hR)
  rw [← hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [R.transpose.nonsing_inv_mul htunit, Matrix.mul_one]

theorem zeroHodge_pullback (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : 0 < R.det) (hG : R.transpose * H * R = G) (a : V) :
    R.det • zeroHodge H a = zeroHodge G a := by
  simp only [zeroHodge, gram_sqrt_pullback R G H hR hG, mul_smul]

theorem oneHodge_pullback (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : 0 < R.det) (hG : R.transpose * H * R = G) (c : Fin 4 → V) :
    threeFormPullback R (oneHodge H c) = oneHodge G (oneFormPullback R c) := by
  unfold threeFormPullback oneHodge oneFormPullback
  rw [matrixApply_smul, smul_smul, ← matrixApply_mul,
    gram_inverse_pullback R G H hR hG, matrixApply_mul,
    ← gram_sqrt_pullback R G H hR hG]

theorem zeroHodge_map (e : V →L[ℝ] W) (G : Matrix (Fin 4) (Fin 4) ℝ) (a : V) :
    zeroHodge G (e a) = e (zeroHodge G a) := (e.map_smul _ _).symm

theorem oneHodge_map (e : V →L[ℝ] W) (G : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → V) :
    oneHodge G (fun i => e (c i)) = fun i => e (oneHodge G c i) := by
  unfold oneHodge
  rw [matrixApply_map]
  funext i
  exact (e.map_smul _ _).symm

#print axioms zeroHodge_pullback
#print axioms oneHodge_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
