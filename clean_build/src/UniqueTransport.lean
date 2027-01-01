import FiniteTransport
import Lean.Elab.Tactic.Omega

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

def transport_linear (m : ℕ) : Poly →ₗ[ℝ] Poly where
  toFun := transport m
  map_add' := transport_add m
  map_smul' := transport_smul m

theorem transport_C (m : ℕ) (r : ℝ) :
    transport m (MvPolynomial.C r) = MvPolynomial.C ((m : ℝ) * r) := by
  simp only [transport, euler, laplace, MvPolynomial.pderiv_C, mul_zero, map_zero,
    Finset.sum_const_zero, smul_zero, add_zero, sub_zero, MvPolynomial.smul_eq_C_mul, map_mul]

private def monomialWeight (s : Fin 4 →₀ ℕ) : ℕ := ∑ j, s j

private theorem monomialWeight_add_single (s : Fin 4 →₀ ℕ) (i : Fin 4) :
    monomialWeight (s + Finsupp.single i 1) = monomialWeight s + 1 := by
  have hsingle : (∑ j : Fin 4, (Finsupp.single i (1 : ℕ)) j) = 1 := by
    calc
      _ = (Finsupp.single i (1 : ℕ)) i :=
        Finset.sum_eq_single i
          (fun j _ hji => by simp [Finsupp.single_apply, hji, Ne.symm hji]) (by simp)
      _ = 1 := Finsupp.single_eq_same
  simp only [monomialWeight, Finsupp.add_apply, Finset.sum_add_distrib, hsingle]

private theorem coeff_euler_term (p : Poly) (s : Fin 4 →₀ ℕ) (i : Fin 4) :
    (MvPolynomial.X i * MvPolynomial.pderiv i p).coeff s = (s i : ℝ) * p.coeff s := by
  classical
  by_cases hi : i ∈ s.support
  · have hpos : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr hpos
    have hcoord : (s - Finsupp.single i 1 : Fin 4 →₀ ℕ) i + 1 = s i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      exact Nat.sub_add_cancel hpos
    have hcast : ((s - Finsupp.single i 1 : Fin 4 →₀ ℕ) i : ℝ) + 1 = (s i : ℝ) := by
      exact_mod_cast hcoord
    rw [MvPolynomial.coeff_X_mul', if_pos hi, MvPolynomial.coeff_pderiv,
      tsub_add_cancel_of_le hle, hcast, mul_comm]
  · have hz : s i = 0 := Finsupp.notMem_support_iff.mp hi
    simp only [MvPolynomial.coeff_X_mul', if_neg hi, hz, Nat.cast_zero, zero_mul]

private theorem coeff_euler (p : Poly) (s : Fin 4 →₀ ℕ) :
    (euler p).coeff s = (∑ i, (s i : ℝ)) * p.coeff s := by
  rw [euler, MvPolynomial.coeff_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => coeff_euler_term p s i)

private theorem coeff_laplace_top (p : Poly) (s : Fin 4 →₀ ℕ)
    (hmax : ∀ u ∈ p.support, monomialWeight u ≤ monomialWeight s) :
    (laplace p).coeff s = 0 := by
  rw [laplace, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hu : p.coeff (s + Finsupp.single i 1 + Finsupp.single i 1) = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hs
    have hc := hmax _ hs
    rw [monomialWeight_add_single, monomialWeight_add_single] at hc
    omega
  simp only [MvPolynomial.coeff_pderiv, hu, zero_mul]

theorem transport_injective (m : ℕ) (hm : 0 < m) : Function.Injective (transport m) := by
  classical
  change Function.Injective (transport_linear m)
  intro p q hpq
  apply sub_eq_zero.mp
  let r := p - q
  change r = 0
  have hzero : transport m r = 0 := by
    change transport_linear m (p - q) = 0
    rw [map_sub, hpq, sub_self]
  by_contra hne
  obtain ⟨s, hs, hmax⟩ :=
    Finset.exists_max_image r.support monomialWeight (MvPolynomial.support_nonempty.mpr hne)
  have hsne : r.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hcoeff : (transport m r).coeff s = ((m : ℝ) + ∑ i, (s i : ℝ)) * r.coeff s := by
    change MvPolynomial.lcoeff ℝ s (transport m r) = _
    simp only [transport, map_sub, map_add, map_smul, MvPolynomial.lcoeff_apply, coeff_euler,
      coeff_laplace_top r s hmax, smul_eq_mul, mul_zero, sub_zero, add_mul]
  have hcoeff0 : (transport m r).coeff s = 0 := by
    change MvPolynomial.lcoeff ℝ s (transport m r) = 0
    rw [hzero, map_zero]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) + ∑ i, (s i : ℝ) :=
    add_pos_of_pos_of_nonneg hmR (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg (s i)))
  exact (mul_ne_zero hpos.ne' hsne) (hcoeff.symm.trans hcoeff0)

theorem vectorTransport_injective {I : Type*} (m : ℕ) (hm : 0 < m) :
    Function.Injective (vectorTransport (I := I) m) := by
  intro p q hpq
  funext i
  exact transport_injective m hm (congrFun hpq i)

theorem solved_unique {I : Type*} {N : ℕ} {L : Corrections I} {a : I → ℝ}
    {p q : ℕ → I → Poly} (hp : solved N L a p) (hq : solved N L a q) :
    ∀ k ≤ N, p k = q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hzero : k = 0
    · subst k
      exact hp.1.trans hq.1.symm
    have hsum : (∑ j ∈ Finset.range k, L (k - j - 1) (p j)) =
        ∑ j ∈ Finset.range k, L (k - j - 1) (q j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hlt : j < k := Finset.mem_range.mp hj
      exact congrArg (L (k - j - 1)) (ih j hlt (hlt.le.trans hk))
    have hpk := hp.2 k hk
    have hqk := hq.2 k hk
    rw [hsum] at hpk
    exact vectorTransport_injective k (Nat.pos_of_ne_zero hzero)
      (add_right_cancel (hpk.trans hqk.symm))

#print axioms transport_linear
#print axioms transport_C
#print axioms transport_injective
#print axioms vectorTransport_injective
#print axioms solved_unique

end Knot036.Gaussian
end
