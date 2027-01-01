import GaussianLine

noncomputable section

open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Gaussian

private theorem coordinate_algebra (p x d₁ d₂ h : Poly) (hhalf : 2*h = 1) :
    x*d₁ - 2*d₂ =
      -p - x*(d₁-h*(x*p)) - 2*(d₂-h*(p+x*d₁)-h*(x*(d₁-h*(x*p)))) := by
  let r := -p - x*(d₁-h*(x*p)) - 2*(d₂-h*(p+x*d₁)-h*(x*(d₁-h*(x*p))))
  calc
    x*d₁ - 2*d₂ = r + (1-2*h)*(p+2*x*d₁-h*x^2*p) := by dsimp [r]; ring
    _ = r := by rw [hhalf, sub_self, zero_mul, add_zero]

private theorem coordinate_conjugation (p : Poly) (i : Fin 4) :
    MvPolynomial.X i * MvPolynomial.pderiv i p -
        (2 : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv i p) =
      -p - MvPolynomial.X i * grad i p - (2 : ℝ) • grad i (grad i p) := by
  simp only [grad, map_sub, Derivation.map_smul, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_self, one_mul]
  simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]
  apply coordinate_algebra
  calc
    (2 : Poly) * MvPolynomial.C (1/2 : ℝ) =
        MvPolynomial.C ((2 : ℝ)*(1/2 : ℝ)) := by rw [map_mul, map_ofNat]
    _ = 1 := by norm_num

theorem conjugation (m : ℕ) (p : Poly) :
    transport m p = ((m : ℝ)-4) • p -
      (∑ i, MvPolynomial.X i * grad i p) - (2 : ℝ) • ∑ i, grad i (grad i p) := by
  have hConstants : (∑ _ : Fin 4, -p) = -((4 : ℝ) • p) := by
    calc
      _ = (4 : ℕ) • (-p) := by simp
      _ = -((4 : ℝ) • p) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ (4 : ℕ), smul_neg] <;> norm_num
  calc
    transport m p = (m : ℝ) • p + ∑ i,
        (MvPolynomial.X i * MvPolynomial.pderiv i p -
          (2 : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
      simp only [transport, euler, laplace, Finset.smul_sum, Finset.sum_sub_distrib]
      abel
    _ = (m : ℝ) • p + ∑ i, (-p - MvPolynomial.X i * grad i p -
        (2 : ℝ) • grad i (grad i p)) := by
      exact congrArg ((m : ℝ) • p + ·) (Finset.sum_congr rfl fun i _ =>
        coordinate_conjugation p i)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hConstants, ← Finset.smul_sum, sub_smul]
      abel

theorem packet_conjugation (m : ℕ) (p : Poly) (z : Fin 4 → ℝ) :
    packet (transport m p) z = ((m : ℝ)-4) * packet p z -
      (∑ i, z i * packet (grad i p) z) - 2 * ∑ i, packet (grad i (grad i p)) z := by
  have hFirst : (∑ i, z i * (bell z * MvPolynomial.eval z (grad i p))) =
      bell z * ∑ i, z i * MvPolynomial.eval z (grad i p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSecond : (∑ i, bell z * MvPolynomial.eval z (grad i (grad i p))) =
      bell z * ∑ i, MvPolynomial.eval z (grad i (grad i p)) :=
    (Finset.mul_sum _ _ _).symm
  rw [conjugation]
  simp only [packet, MvPolynomial.smul_eq_C_mul, map_sub, map_mul, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, hFirst, hSecond]
  ring

#print axioms conjugation
#print axioms packet_conjugation

end Knot036.Gaussian
end
