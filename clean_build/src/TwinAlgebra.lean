import DiracFirst036
import TwinConnection

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem kron_identity_transpose (P : Spin) :
    (P ⊗ₖ (1 : Hue))ᵀ = Pᵀ ⊗ₖ (1 : Hue) := by
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst b
    rfl
  · simp [h, Ne.symm h]

private theorem neg_kron (P : Spin) : -(P ⊗ₖ (1 : Hue)) = (-P) ⊗ₖ (1 : Hue) := by
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.kronecker_apply, Matrix.neg_apply, neg_mul]

theorem primary_matrix (k : Fin 4) : fibreMatrix (primary k) = asdFin k ⊗ₖ (1 : Hue) := by
  simp only [primary, fibreMatrix_spinLift, planeMatrix_asdSpin, asdFin]

theorem secondary_matrix (k : Fin 4) :
    fibreMatrix (secondary k) = (-(asdFin k)ᵀ) ⊗ₖ (1 : Hue) := by
  simp only [secondary, fibreMatrix_neg, fibreMatrix_adjoint, primary_matrix,
    kron_identity_transpose, neg_kron]

private theorem lift_clifford {σ τ : Fin 4 → FlatOp} {P Q : Fin 4 → Spin}
    (hσ : ∀ i, fibreMatrix (σ i) = P i ⊗ₖ (1 : Hue))
    (hτ : ∀ i, fibreMatrix (τ i) = Q i ⊗ₖ (1 : Hue))
    (hPQ : symbolProduct P Q) : flatClifford σ τ := by
  intro i j
  apply fibreMatrix_injective
  simp only [fibreMatrix_add, fibreMatrix_mul, hσ, hτ, ← Matrix.mul_kronecker_mul,
    one_mul, ← Matrix.add_kronecker, hPQ i j]
  by_cases hij : i = j
  · simp only [ite_eq_left hij, ← neg_kron, Matrix.add_kronecker,
      Matrix.one_kronecker_one, fibreMatrix_neg, fibreMatrix_smul, fibreMatrix_one, two_smul]
  · simp only [ite_eq_right hij, Matrix.zero_kronecker, fibreMatrix_zero]

theorem primary_clifford : flatClifford primary secondary :=
  lift_clifford primary_matrix secondary_matrix target_symbolProduct

theorem secondary_clifford : flatClifford secondary primary :=
  lift_clifford secondary_matrix primary_matrix source_symbolProduct

private theorem tangent_primary (M : TangentMat) (hM : M.adjoint = -M) (k : Fin 4) :
    spinLift (spinRep M) * primary k - primary k * spinLift M =
      ∑ j : Fin 4, planeMatrix M j k • primary j := by
  have hSkew : (planeMatrix M)ᵀ = -planeMatrix M := by
    rw [← planeMatrix_adjoint, hM, planeMatrix_neg]
  have h :
      spinRep M * asdSpin k - asdSpin k * M =
        ∑ j : Fin 4, planeMatrix M j k • asdSpin j := by
    apply planeMatrix_injective
    simpa only [planeMatrix_sub, planeMatrix_mul, planeMatrix_spinRep, planeMatrix_asdSpin,
      planeMatrix_sum, planeMatrix_smul, asdFin] using spinAction_asd (planeMatrix M) hSkew k
  simpa only [map_sub, spinLift_mul, map_sum, map_smul, primary] using congrArg spinLift h

private theorem adjoint_product (L M : FlatOp) : (L * M).adjoint = M.adjoint * L.adjoint :=
  ContinuousLinearMap.adjoint_comp L M

private theorem tangent_secondary (M : TangentMat) (hM : M.adjoint = -M) (k : Fin 4) :
    spinLift M * secondary k - secondary k * spinLift (spinRep M) =
      ∑ j : Fin 4, planeMatrix M j k • secondary j := by
  let J : FlatOp ≃ₗᵢ[ℝ] FlatOp := ContinuousLinearMap.adjoint
  have hAdjM : (spinLift M).adjoint = -spinLift M := by
    rw [spinLift_adjoint, hM, map_neg]
  have hAdjRep : (spinLift (spinRep M)).adjoint = -spinLift (spinRep M) := by
    rw [spinLift_adjoint, spinRep_skew, map_neg]
  have h := congrArg J (tangent_primary M hM k)
  simp only [map_sub, map_sum, map_smul] at h
  change (spinLift (spinRep M) * primary k).adjoint -
      (primary k * spinLift M).adjoint =
      ∑ j : Fin 4, planeMatrix M j k • (primary j).adjoint at h
  have hn := congrArg (fun L : FlatOp => -L) h
  simp only [adjoint_product, hAdjM, hAdjRep, mul_neg, neg_mul, neg_sub,
    ← Finset.sum_neg_distrib] at hn
  calc
    _ = -(spinLift M * (primary k).adjoint) -
        -((primary k).adjoint * spinLift (spinRep M)) := by
      unfold secondary
      apply fibreMatrix_injective
      simp only [fibreMatrix_sub,fibreMatrix_mul,fibreMatrix_neg,mul_neg,neg_mul]
    _ = ∑ j : Fin 4, -(planeMatrix M j k • (primary j).adjoint) := hn
    _ = _ := Finset.sum_congr rfl (fun j _ => (smul_neg _ _).symm)

private theorem common_cancels (L M σ : FlatOp) (K : ColOp) (r : ℝ) (hσ : IsSpin σ) :
    (L + spread K + r • (1 : FlatOp)) * σ - σ * (M + spread K + r • (1 : FlatOp)) =
      L * σ - σ * M := by
  simp only [add_mul, mul_add, hσ.commute K, op_smul_mul, op_mul_smul, one_mul, mul_one]
  abel

theorem primary_compatible (B : TangentConn) (K : Connection RGB) (d₀ : ScalarForm) (W : Set Plane)
    (hb : skewOn B W) :
    spinCompatible primary (sumConn B K d₀) (sumConn (targetConn B) K d₀) B W := by
  intro x hx v k
  have hσ : IsSpin (primary k) := spinLift_isSpin (asdSpin k)
  rw [sumConn_apply (targetConn B) K d₀ x v, sumConn_apply B K d₀ x v]
  exact (common_cancels (spinLift (targetConn B x v)) (spinLift (B x v))
    (primary k) (K x v) (d₀ x v) hσ).trans (tangent_primary (B x v) (hb x hx v) k)

theorem secondary_compatible (B : TangentConn) (K : Connection RGB) (d₀ : ScalarForm) (W : Set Plane)
    (hb : skewOn B W) :
    spinCompatible secondary (sumConn (targetConn B) K d₀) (sumConn B K d₀) B W := by
  intro x hx v k
  have hσ : IsSpin (secondary k) := (spinLift_isSpin (asdSpin k)).adjoint.neg
  rw [sumConn_apply B K d₀ x v, sumConn_apply (targetConn B) K d₀ x v]
  exact (common_cancels (spinLift (B x v)) (spinLift (targetConn B x v))
    (secondary k) (K x v) (d₀ x v) hσ).trans (tangent_secondary (B x v) (hb x hx v) k)

theorem sumConn_halfAdj (B : TangentConn) (K : Connection RGB) (d₀ : ScalarForm) (W : Set Plane)
    (hb : skewOn B W) (hk : skewOn K W) : halfAdj (sumConn B K d₀) d₀ W := by
  intro x hx v
  let J : FlatOp ≃ₗᵢ[ℝ] FlatOp := ContinuousLinearMap.adjoint
  rw [sumConn_apply]
  change J (spinLift (B x v) + spread (K x v) + d₀ x v • (1 : FlatOp)) = _
  rw [map_add, map_add, map_smul]
  change (spinLift (B x v)).adjoint + (spread (K x v)).adjoint +
    d₀ x v • (1 : FlatOp).adjoint = _
  rw [spinLift_adjoint, hb x hx v, map_neg, ← spread_adjoint, hk x hx v, map_neg,
    ContinuousLinearMap.adjoint_one]
  apply fibreMatrix_injective
  ext i j
  simp only [fibreMatrix_add, fibreMatrix_neg, fibreMatrix_smul,
    Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

#print axioms primary_matrix
#print axioms secondary_matrix
#print axioms primary_clifford
#print axioms secondary_clifford
#print axioms primary_compatible
#print axioms secondary_compatible
#print axioms sumConn_halfAdj

end Knot036.Chart
