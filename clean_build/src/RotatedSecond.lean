import SynchronousTwist

noncomputable section

open scoped Matrix BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem scalar_row_one (J : Jet I) (a : ℝ) (i j : I) :
    applyRows J.correct 1 (scalarId a) i j =
      (-(2 : ℝ)) • (∑ k : Fin 4, ∑ l : Fin 4,
        J.second 1 i j k l * grad k (grad l (MvPolynomial.C a))) +
      (2 : ℝ) • (∑ k : Fin 4, J.first 1 i j k * grad k (MvPolynomial.C a)) +
      (2 : ℝ) • (J.potential 0 i j * MvPolynomial.C a) := by
  simp only [applyRows, Jet.correct, one_ne_zero, if_false, show (1 : ℕ) - 1 = 0 from rfl]
  refine (Fintype.sum_eq_single j ?_).trans ?_
  · intro b hb
    simp [scalarId, hb, grad]
  · simp [scalarId]

private theorem rotated_scalar_rows (J K : Jet I) (a : ℝ)
    (R : Fin 4 → Fin 4 → I → I → ℝ) (V : Matrix I I ℝ)
    (hSecond : J.second 1 = K.second 1)
    (hFirst : ∀ u v k, J.first 1 u v k - K.first 1 u v k = radialField R k u v)
    (hPotential : ∀ u v, J.potential 0 u v - K.potential 0 u v = MvPolynomial.C (V u v))
    (hSkew : ∀ k l u v, R k l u v = -R l k u v) :
    applyRows J.correct 1 (scalarId a) - applyRows K.correct 1 (scalarId a) =
      (2 * a) • (fun i j => MvPolynomial.C (V i j) : KernelMatrix I) := by
  funext i j
  simp only [Pi.sub_apply, Pi.smul_apply, scalar_row_one, hSecond, add_sub_add_comm,
    sub_self, zero_add, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_mul, hFirst, hPotential]
  have hRad :
      (2 : ℝ) • (∑ k, radialField R k i j * grad k (MvPolynomial.C a)) = 0 :=
    (radialAct_apply (radialField R) i j (MvPolynomial.C a)).symm.trans
      (radialAct_const (radialField R) (radialField_radial R hSkew) i j a)
  rw [hRad, zero_add]
  simp only [MvPolynomial.smul_eq_C_mul, ← map_mul]
  exact congrArg (MvPolynomial.C : ℝ →+* Poly) (by ring)

theorem rotated_second (J K : Jet I) (a : ℝ) (U W : ℕ → KernelMatrix I)
    (R : Fin 4 → Fin 4 → I → I → ℝ) (V : Matrix I I ℝ)
    (hU : matrixSolved J.correct a U) (hW : matrixSolved K.correct a W)
    (hJ₀ : ∀ p, J.correct 0 p = 0) (hK₀ : ∀ p, K.correct 0 p = 0)
    (hSecond : J.second 1 = K.second 1)
    (hFirst : ∀ u v k, J.first 1 u v k - K.first 1 u v k = radialField R k u v)
    (hPotential : ∀ u v, J.potential 0 u v - K.potential 0 u v = MvPolynomial.C (V u v))
    (hSkew : ∀ k l u v, R k l u v = -R l k u v) :
    U 2 - W 2 = -(a • (fun i j => MvPolynomial.C (V i j) : KernelMatrix I)) := by
  let CV : KernelMatrix I := fun i j => MvPolynomial.C (V i j)
  change U 2 - W 2 = -(a • CV)
  have hRows := rotated_scalar_rows J K a R V hSecond hFirst hPotential hSkew
  change applyRows J.correct 1 (scalarId a) - applyRows K.correct 1 (scalarId a) =
    (2 * a) • CV at hRows
  have hConst : mt 2 (a • CV) = (2 * a) • CV := by
    funext i j
    simp only [mt, CV, Pi.smul_apply, transport_smul, transport_C]
    simp only [MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have hNeg : mt 2 (-(a • CV)) = -((2 * a) • CV) := by
    calc
      mt 2 (-(a • CV)) = -mt 2 (a • CV) := by
        funext i j
        exact (transport_linear 2).map_neg ((a • CV) i j)
      _ = -((2 * a) • CV) := congrArg Neg.neg hConst
  apply mt_injective 2 (by decide)
  rw [mt_sub, eq_neg_of_add_eq_zero_left (hU.two hJ₀), eq_neg_of_add_eq_zero_left (hW.two hK₀),
    hNeg, ← hRows]
  abel

theorem rotated_second_eval (J K : Jet I) (a : ℝ) (U W : ℕ → KernelMatrix I)
    (R : Fin 4 → Fin 4 → I → I → ℝ) (V : Matrix I I ℝ)
    (hU : matrixSolved J.correct a U) (hW : matrixSolved K.correct a W)
    (hJ₀ : ∀ p, J.correct 0 p = 0) (hK₀ : ∀ p, K.correct 0 p = 0)
    (hSecond : J.second 1 = K.second 1)
    (hFirst : ∀ u v k, J.first 1 u v k - K.first 1 u v k = radialField R k u v)
    (hPotential : ∀ u v, J.potential 0 u v - K.potential 0 u v = MvPolynomial.C (V u v))
    (hSkew : ∀ k l u v, R k l u v = -R l k u v) (z : Fin 4 → ℝ) :
    (fun i j => MvPolynomial.eval z ((U 2 - W 2) i j) : Matrix I I ℝ) = -(a • V) := by
  rw [rotated_second J K a U W R V hU hW hJ₀ hK₀ hSecond hFirst hPotential hSkew]
  ext i j
  change MvPolynomial.eval z (-(a • MvPolynomial.C (V i j))) = -(a * V i j)
  simp only [map_neg, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

#print axioms rotated_second
#print axioms rotated_second_eval

end Knot036.Gaussian

end
