import ParallelRows036
import TransportLine

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix

namespace Knot036.Gaussian

open MvPolynomial

variable {I : Type*}

private theorem map_weighted (L : Poly →ₗ[ℝ] Poly) (c : Fin 4 → ℝ) (p : Fin 4 → Poly) :
    L (∑ k, C (c k) * p k) = ∑ k, C (c k) * L (p k) := by
  simp only [← MvPolynomial.smul_eq_C_mul, map_sum, map_smul]

theorem transport_linearP (W : M4 I) (i j : I) :
    transport 1 (linearP W i j) = (2 : ℝ) • linearP W i j := by
  calc
    _ = ∑ k, C (W k i j) * transport 1 (X k) :=
      map_weighted (transport_linear 1) (fun k => W k i j) X
    _ = _ := by
      simp only [transport_one_X, linearP, Algebra.mul_smul_comm, Finset.smul_sum]

theorem transport_linearP_mul (W : M4 I) (p : Poly) (i j : I) :
    transport 2 (linearP W i j * p) = linearP W i j * transport 1 p -
      (4 : ℝ) • (∑ k, C (W k i j) * grad k p) := by
  have hMul (q : Poly) : linearP W i j * q = ∑ k, C (W k i j) * (X k * q) := by
    simp only [linearP, Finset.sum_mul, mul_assoc]
  calc
    _ = ∑ k, C (W k i j) * transport 2 (X k * p) :=
      (congrArg (transport 2) (hMul p)).trans
        (map_weighted (transport_linear 2) (fun k => W k i j) (fun k => X k * p))
    _ = _ := by
      simp only [transport_two_X_mul, mul_sub, Algebra.mul_smul_comm, Finset.sum_sub_distrib,
        ← Finset.smul_sum, ← hMul]

theorem transport_quadraticP (U : M44 I) (i j : I) :
    transport 2 (quadraticP U i j) = (4 : ℝ) • (quadraticP U i j - C (wdiag U i j)) := by
  have hSingle (k : Fin 4) :
      (∑ l, C (U k l i j) * (if k = l then (1 : Poly) else 0)) = C (U k k i j) := by
    rw [Fintype.sum_eq_single k]
    · simp
    · intro l hl
      simp [Ne.symm hl]
  have hDiag :
      (∑ k, ∑ l, C (U k l i j) * (if k = l then (1 : Poly) else 0)) = C (wdiag U i j) := by
    simp only [hSingle, wdiag, Matrix.sum_apply, map_sum]
  calc
    _ = ∑ k, ∑ l, C (U k l i j) * transport 2 (X k * X l) := by
      change (transport_linear 2) (∑ k, ∑ l, C (U k l i j) * (X k * X l)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact map_weighted (transport_linear 2) (fun l => U k l i j) (fun l => X k * X l)
    _ = _ := by
      simp only [transport_two_XX, Algebra.mul_smul_comm, mul_sub, ← Finset.smul_sum,
        Finset.sum_sub_distrib, hDiag, quadraticP]

theorem geo_linearP (D : Geo) (b : Drift) (W : M4 I) (a : ℝ)
    (hs : ∀ k l, D k l = D l k) (i j : I) :
    geoOp D b (C a * linearP W i j) = linearP W i j * geoOp D b (C a) +
      C (2 : ℝ) * C a * ((∑ k, wmixed D W i j k * X k) + C (wdrift b W i j)) := by
  let G : Poly := geoOp D b (C a)
  let H : Poly := C (2 : ℝ) * C a
  let M (l : Fin 4) : Poly := ∑ k, D k l * X k
  have hInput : C a * linearP W i j = ∑ l, C (W l i j) * (X l * C a) := by
    rw [linearP, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hRead :
      geoOp D b (C a * linearP W i j) = ∑ l, C (W l i j) * geoOp D b (X l * C a) :=
    (congrArg (geoOp D b) hInput).trans
      (map_weighted (geoOp_linear D b) (fun l => W l i j) (fun l => X l * C a))
  have hGrad (k : Fin 4) : grad k (C a) = -((1 / 2 : ℝ) • (X k * C a)) := by
    simp only [grad, MvPolynomial.pderiv_C, zero_sub]
  have hFourHalf : (4 : ℝ) * (1 / 2 : ℝ) = 2 := by norm_num
  have hLinearSource (l : Fin 4) :
      (4 : ℝ) • (∑ k, D k l * grad k (C a)) = -(H * M l) := by
    have he : (∑ k, D k l * (X k * C a)) = C a * M l := by
      dsimp only [M]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    simp only [hGrad, mul_neg, Algebra.mul_smul_comm, Finset.sum_neg_distrib, ← Finset.smul_sum,
      smul_neg, smul_smul, hFourHalf, he]
    simp only [MvPolynomial.smul_eq_C_mul, H, mul_assoc]
  have hCoord (l : Fin 4) :
      geoOp D b (X l * C a) = X l * G + H * (M l + C (b l)) := by
    rw [geoOp_X D b (C a) hs l, hLinearSource]
    simp only [G, H, sub_neg_eq_add, mul_add, MvPolynomial.smul_eq_C_mul]
    ring
  have hTerm (l : Fin 4) :
      C (W l i j) * geoOp D b (X l * C a) =
        C (W l i j) * (X l * G) + C (W l i j) * (H * (M l + C (b l))) := by
    rw [hCoord, mul_add]
  have hBase : (∑ l, C (W l i j) * (X l * G)) = linearP W i j * G := by
    simp only [linearP, Finset.sum_mul, mul_assoc]
  have hMix :
      (∑ l, C (W l i j) * M l) = ∑ k, wmixed D W i j k * X k := by
    simp only [M, wmixed, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  have hDrift : (∑ l, C (W l i j) * C (b l)) = (C (wdrift b W i j) : Poly) := by
    simp only [wdrift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  have hResidual :
      (∑ l, C (W l i j) * (H * (M l + C (b l)))) =
        H * ((∑ l, C (W l i j) * M l) + ∑ l, C (W l i j) * C (b l)) := by
    calc
      _ = ∑ l, H * (C (W l i j) * M l + C (W l i j) * C (b l)) :=
        Finset.sum_congr rfl (fun l _ => by ring)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hRead]
  simp only [hTerm, Finset.sum_add_distrib, hBase, hResidual, hMix, hDrift, G, H]

#print axioms transport_linearP
#print axioms transport_linearP_mul
#print axioms transport_quadraticP
#print axioms geo_linearP

end Knot036.Gaussian

end
