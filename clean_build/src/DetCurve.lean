import PhysicalBlocks

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

private def detSlope (F D : Spin) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i, (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase i, F (σ j) j) • D (σ i) i

private theorem det_slope (M : ℝ → Spin) (F D : Spin) (hM : M 0 = F)
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) 0) :
    HasDerivAt (fun t => (M t).det) (detSlope F D) 0 := by
  have hProd (σ : Equiv.Perm (Fin 4)) :
      HasDerivAt (fun t => ∏ i, M t (σ i) i)
        (∑ i, (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase i, F (σ j) j) • D (σ i) i) 0 := by
    simpa only [hM] using
      (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin 4))) (fun i _ => hd (σ i) i))
  simpa only [Matrix.det_apply', detSlope] using
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
      (fun σ _ => (hProd σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)))

private theorem sq_deriv_zero : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
  simpa using (hasDerivAt_pow 2 (0 : ℝ))

private theorem det_linear_factor (A : Spin) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  let p : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • A.map (Polynomial.C : ℝ →+* Polynomial ℝ)).det.divX.divX
  have hFun : (fun t : ℝ => (1 + t • A).det) =
      fun t => 1 + A.trace * t + p.eval t * t ^ 2 :=
    funext (fun t => Matrix.det_one_add_smul t A)
  rw [hFun]
  have hLinear := ((hasDerivAt_id' (0 : ℝ)).const_mul A.trace).const_add 1
  have hRemainder := (p.hasDerivAt (0 : ℝ)).mul sq_deriv_zero
  simpa only [mul_one, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, Pi.add_def] using!
    hLinear.add hRemainder

theorem jacobi_curve (M : ℝ → Spin) (F B G : Spin) (hM : M 0 = F)
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) ((F * B - G * F) i j) 0) :
    HasDerivAt (fun t => (M t).det) (F.det * (B.trace - G.trace)) 0 := by
  let D : Spin := F * B - G * F
  let Q : Spin := (-G) * F * B
  let N (t : ℝ) : Spin := (1 + t • (-G)) * F * (1 + t • B)
  have hN : N 0 = F := by simp [N]
  have hExpand (t : ℝ) : N t = F + t • D + t ^ 2 • Q := by
    simp only [N, D, Q, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, pow_two, smul_add, smul_sub, neg_mul, smul_neg, sub_eq_add_neg] <;> abel
  have hdN (i j : Fin 4) : HasDerivAt (fun t => N t i j) (D i j) 0 := by
    have he : (fun t => N t i j) = fun t : ℝ => F i j + t * D i j + t ^ 2 * Q i j := by
      funext t
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun A : Spin => A i j) (hExpand t)
    rw [he]
    have hFirst := ((hasDerivAt_id' (0 : ℝ)).mul_const (D i j)).const_add (F i j)
    simpa only [one_mul, zero_mul, add_zero, Pi.add_def] using! hFirst.add (sq_deriv_zero.mul_const (Q i j))
  have hResult : HasDerivAt (fun t => (N t).det) (F.det * (B.trace - G.trace)) 0 := by
    have he : (fun t => (N t).det) =
        fun t : ℝ => (1 + t • (-G)).det * F.det * (1 + t • B).det := by
      funext t
      simp only [N, Matrix.det_mul]
    rw [he]
    refine (((det_linear_factor (-G)).mul_const F.det).mul (det_linear_factor B)).congr_deriv ?_
    simp only [zero_smul, add_zero, Matrix.det_one, Matrix.trace_neg, one_mul, mul_one] <;> ring
  exact (det_slope M F D hM hd).congr_deriv
    ((det_slope N F D hN hdN).deriv.symm.trans hResult.deriv)

#print axioms jacobi_curve

end Knot036.Chart
end
