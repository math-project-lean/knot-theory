import HSPair
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Abel

noncomputable section

open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Gaussian

abbrev Poly := MvPolynomial (Fin 4) ℝ

def euler (p : Poly) : Poly :=
  ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i p

def laplace (p : Poly) : Poly :=
  ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

def transport (m : ℕ) (p : Poly) : Poly :=
  (m : ℝ) • p + euler p - (2 : ℝ) • laplace p

private theorem euler_add (p q : Poly) : euler (p + q) = euler p + euler q := by
  simp only [euler, map_add, mul_add, Finset.sum_add_distrib]

private theorem euler_smul (r : ℝ) (p : Poly) : euler (r • p) = r • euler p := by
  simp only [euler, Derivation.map_smul, Algebra.mul_smul_comm, Finset.smul_sum]

private theorem laplace_add (p q : Poly) : laplace (p + q) = laplace p + laplace q := by
  simp only [laplace, map_add, Finset.sum_add_distrib]

private theorem laplace_smul (r : ℝ) (p : Poly) : laplace (r • p) = r • laplace p := by
  simp only [laplace, Derivation.map_smul, Finset.smul_sum]

theorem transport_add (m : ℕ) (p q : Poly) :
    transport m (p + q) = transport m p + transport m q := by
  simp only [transport, euler_add, laplace_add, smul_add]
  abel

theorem transport_smul (m : ℕ) (r : ℝ) (p : Poly) :
    transport m (r • p) = r • transport m p := by
  simp only [transport, euler_smul, laplace_smul, smul_sub, smul_add]
  rw [smul_comm (m : ℝ) r p, smul_comm (2 : ℝ) r (laplace p)]

private def transportLinear (m : ℕ) : Poly →ₗ[ℝ] Poly where
  toFun := transport m
  map_add' := transport_add m
  map_smul' := transport_smul m

private def exponentDegree (s : Fin 4 →₀ ℕ) : ℕ := ∑ i, s i

private theorem euler_monomial (s : Fin 4 →₀ ℕ) (a : ℝ) :
    euler (MvPolynomial.monomial s a) =
      (exponentDegree s : ℝ) • MvPolynomial.monomial s a := by
  simp only [euler, MvPolynomial.X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul ℝ,
    exponentDegree, Finset.sum_smul]

private theorem exponentDegree_drop (s : Fin 4 →₀ ℕ) (i : Fin 4) (hi : s i ≠ 0) :
    exponentDegree (s - Finsupp.single i 1 - Finsupp.single i 1) < exponentDegree s := by
  unfold exponentDegree
  apply Finset.sum_lt_sum
  · intro j _
    simp only [Finsupp.tsub_apply]
    exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hi) (by decide))

theorem transport_surjective (m : ℕ) (hm : 0 < m) : Function.Surjective (transport m) := by
  let L := transportLinear m
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hMonomial : ∀ k : ℕ, ∀ (s : Fin 4 →₀ ℕ) (a : ℝ), exponentDegree s = k →
      MvPolynomial.monomial s a ∈ L.range := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s a hs
      let P : Poly := MvPolynomial.monomial s a
      have hLap : laplace P ∈ L.range := by
        unfold laplace
        apply Submodule.sum_mem
        intro i _
        change MvPolynomial.pderiv i
          (MvPolynomial.pderiv i (MvPolynomial.monomial s a)) ∈ L.range
        rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
        by_cases hi : s i = 0
        · simp [hi]
        · have hDrop :
              exponentDegree (s - Finsupp.single i 1 - Finsupp.single i 1) < k :=
            (exponentDegree_drop s i hi).trans_eq hs
          exact ih _ hDrop _ _ rfl
      have hTrans : transport m P ∈ L.range :=
        LinearMap.mem_range.mpr ⟨P, rfl⟩
      have hCorrected : transport m P + (2 : ℝ) • laplace P ∈ L.range :=
        L.range.add_mem hTrans (L.range.smul_mem 2 hLap)
      have hDiagonal :
          transport m P + (2 : ℝ) • laplace P = ((m : ℝ) + (k : ℝ)) • P := by
        rw [transport, sub_add_cancel, add_smul]
        exact congrArg ((m : ℝ) • P + ·) ((euler_monomial s a).trans
          (congrArg (fun j : ℕ => (j : ℝ) • P) hs))
      have hScaled : ((m : ℝ) + (k : ℝ)) • P ∈ L.range :=
        hDiagonal ▸ hCorrected
      have hNonzero : (m : ℝ) + (k : ℝ) ≠ 0 :=
        ne_of_gt (add_pos_of_pos_of_nonneg hmR (Nat.cast_nonneg k))
      simpa only [smul_smul, inv_mul_cancel₀ hNonzero, one_smul] using
        L.range.smul_mem ((m : ℝ) + (k : ℝ))⁻¹ hScaled
  intro p
  have hp : p ∈ L.range := by
    induction p using MvPolynomial.induction_on' with
    | monomial s a => exact hMonomial (exponentDegree s) s a rfl
    | add p q hp hq => exact L.range.add_mem hp hq
  exact LinearMap.mem_range.mp hp

#print axioms transport_add
#print axioms transport_smul
#print axioms transport_surjective

end Knot036.Gaussian
end
