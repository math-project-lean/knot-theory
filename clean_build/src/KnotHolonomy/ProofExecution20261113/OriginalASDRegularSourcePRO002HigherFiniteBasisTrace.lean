import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyHasItsPrimalDualMetricGrams

noncomputable section
open scoped BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace

private theorem sum_two_slots {ι W : Type*} [Fintype ι] [AddCommMonoid W]
    (F : (Fin 2 → ι) → W) :
    (∑ a, F a) = ∑ i, ∑ j, F ![i,j] := by
  classical
  calc
    _ = ∑ a : ι × ι, F ![a.1,a.2] := by
      apply Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => ι)
      intro a
      congr 1
      funext j
      fin_cases j <;> rfl
    _ = _ := Fintype.sum_prod_type _

/-- The exact inverse Gram matrix contracts a vector-valued bilinear tensor
in any finite basis to its trace in the given orthonormal basis. This is the
finite algebra of the original all-rank tensor contraction, with no analytic
or measurability premise. -/
theorem same_inverse_gram_contracts_to_the_orthonormal_trace
    {ι X W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommGroup W] [Module ℝ W]
    (o : OrthonormalBasis ι ℝ X) (D : Module.Basis ι ℝ X)
    (T : MultilinearMap ℝ (fun _ : Fin 2 => X) W) :
    (∑ a, T ![o a,o a]) =
      ∑ i, ∑ j, (Matrix.gram ℝ D)⁻¹ i j • T ![D i,D j] := by
  classical
  let A : Matrix ι ι ℝ := o.toBasis.toMatrix D
  let B : Matrix ι ι ℝ := D.toMatrix o.toBasis
  have hAB : A * B = 1 := o.toBasis.toMatrix_mul_toMatrix_flip D
  have hBA : B * A = 1 := D.toMatrix_mul_toMatrix_flip o.toBasis
  have hGram : Aᵀ * A = Matrix.gram ℝ D := by
    ext i j
    change (Aᵀ * A) i j = inner ℝ (D i) (D j)
    rw [← o.repr.inner_map_map (D i) (D j),PiLp.inner_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    change ((o.repr (D i)).ofLp a) * ((o.repr (D j)).ofLp a) =
      inner ℝ ((o.repr (D i)).ofLp a) ((o.repr (D j)).ofLp a)
    simp [RCLike.inner_apply,mul_comm]
  have hInv : (Matrix.gram ℝ D)⁻¹ = B * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [←hGram]
    calc
      (B * Bᵀ) * (Aᵀ * A) = B * (Bᵀ * Aᵀ) * A := by noncomm_ring
      _ = 1 := by rw [←Matrix.transpose_mul,hAB,Matrix.transpose_one,mul_one,hBA]
  have hB (a : ι) : ∑ i : ι, B i a • D i = o a :=
    D.sum_toMatrix_smul_self o.toBasis a
  have hExpand (a : ι) :
      T ![o a,o a] = ∑ i, ∑ j, (B i a * B j a) • T ![D i,D j] := by
    have he : T (fun _ : Fin 2 => o a) =
        ∑ i : Fin 2 → ι, (∏ t : Fin 2, B (i t) a) • T (fun t => D (i t)) := by
      rw [show (fun _ : Fin 2 => o a) =
        (fun _ : Fin 2 => ∑ i : ι, B i a • D i) from funext fun _ => (hB a).symm]
      rw [T.map_sum]
      exact Finset.sum_congr rfl fun i _ => T.map_smul_univ _ _
    have hConst : (![o a,o a] : Fin 2 → X) = fun _ => o a := by
      funext t
      fin_cases t <;> rfl
    rw [hConst,he,sum_two_slots]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hSlots : (fun t : Fin 2 => D (![i,j] t)) = ![D i,D j] := by
      funext t
      fin_cases t <;> rfl
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hSlots]
  calc
    _ = ∑ a, ∑ i, ∑ j, (B i a * B j a) • T ![D i,D j] := by simp_rw [hExpand]
    _ = ∑ i, ∑ j, ∑ a, (B i a * B j a) • T ![D i,D j] := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, (∑ a, B i a * B j a) • T ![D i,D j] := by
      simp only [Finset.sum_smul]
    _ = _ := by simp only [hInv,Matrix.mul_apply,Matrix.transpose_apply]

/-- The same exact contraction is unchanged by replacing the finite basis.
Both applications retain their own literal Gram matrix. -/
theorem same_inverse_gram_trace_agrees_in_two_finite_bases
    {ι X W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommGroup W] [Module ℝ W]
    (o : OrthonormalBasis ι ℝ X) (D E : Module.Basis ι ℝ X)
    (T : MultilinearMap ℝ (fun _ : Fin 2 => X) W) :
    (∑ i, ∑ j, (Matrix.gram ℝ D)⁻¹ i j • T ![D i,D j]) =
      ∑ i, ∑ j, (Matrix.gram ℝ E)⁻¹ i j • T ![E i,E j] :=
  (same_inverse_gram_contracts_to_the_orthonormal_trace o D T).symm.trans
    (same_inverse_gram_contracts_to_the_orthonormal_trace o E T)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace
