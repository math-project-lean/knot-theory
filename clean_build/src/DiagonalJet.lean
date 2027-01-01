import MatrixTransport
import SeparatedTrace

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {S I : Type*} [Fintype S] [Fintype I]

private theorem sum_sum_mul_last {U V : Type*} [Fintype U] [Fintype V]
    (A : U → V → Poly) (B : V → Poly) :
    (∑ u, ∑ v, A u v * B v) = ∑ v, (∑ u, A u v) * B v := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem tracePoly_correct_three [DecidableEq (S × I)] (J : Jet (S × I)) (a : ℝ) :
    tracePoly (applyRows J.correct 3 (scalarId a)) =
      (-(2 : ℝ)) • (∑ j : Fin 4, ∑ k : Fin 4,
        (∑ u, J.second 3 u u j k) * grad j (grad k (MvPolynomial.C a))) +
      (2 : ℝ) • (∑ j : Fin 4, (∑ u, J.first 3 u u j) * grad j (MvPolynomial.C a)) +
      (2 : ℝ) • ((∑ u, J.potential 2 u u) * MvPolynomial.C a) := by
  have hRow (u : S × I) :
      applyRows J.correct 3 (scalarId a) u u =
        (-(2 : ℝ)) • (∑ j : Fin 4, ∑ k : Fin 4,
          J.second 3 u u j k * grad j (grad k (MvPolynomial.C a))) +
        (2 : ℝ) • (∑ j : Fin 4, J.first 3 u u j * grad j (MvPolynomial.C a)) +
        (2 : ℝ) • (J.potential 2 u u * MvPolynomial.C a) := by
    simp only [applyRows, Jet.correct, show (3 : ℕ) ≠ 0 from by decide, if_false,
      show (3 : ℕ) - 1 = 2 from rfl]
    refine (Fintype.sum_eq_single u ?_).trans ?_
    · intro v hv
      simp [scalarId, hv, grad]
    · simp [scalarId]
  have hSecond :
      (∑ u, ∑ j : Fin 4, ∑ k : Fin 4,
          J.second 3 u u j k * grad j (grad k (MvPolynomial.C a))) =
        ∑ j : Fin 4, ∑ k : Fin 4,
          (∑ u, J.second 3 u u j k) * grad j (grad k (MvPolynomial.C a)) := by
    simpa only [Fintype.sum_prod_type] using
      (sum_sum_mul_last (fun u (jk : Fin 4 × Fin 4) => J.second 3 u u jk.1 jk.2)
        (fun jk => grad jk.1 (grad jk.2 (MvPolynomial.C a))))
  have hFirst :
      (∑ u, ∑ j : Fin 4, J.first 3 u u j * grad j (MvPolynomial.C a)) =
        ∑ j : Fin 4, (∑ u, J.first 3 u u j) * grad j (MvPolynomial.C a) :=
    sum_sum_mul_last (fun u j => J.first 3 u u j) (fun j => grad j (MvPolynomial.C a))
  simp only [tracePoly, hRow, Finset.sum_add_distrib, ← Finset.smul_sum, hSecond, hFirst,
    ← Finset.sum_mul]

private theorem tracePoly_correct_three_sub [DecidableEq (S × I)]
    (J J₀ : Jet (S × I)) (a : ℝ) :
    tracePoly (applyRows J.correct 3 (scalarId a) - applyRows J₀.correct 3 (scalarId a)) =
      (-(2 : ℝ)) • (∑ j : Fin 4, ∑ k : Fin 4,
        (∑ u, (J.second 3 u u j k - J₀.second 3 u u j k)) *
          grad j (grad k (MvPolynomial.C a))) +
      (2 : ℝ) • (∑ j : Fin 4,
        (∑ u, (J.first 3 u u j - J₀.first 3 u u j)) * grad j (MvPolynomial.C a)) +
      (2 : ℝ) • ((∑ u, (J.potential 2 u u - J₀.potential 2 u u)) * MvPolynomial.C a) := by
  simp only [tracePoly_sub, tracePoly_correct_three, add_sub_add_comm, ← smul_sub,
    ← Finset.sum_sub_distrib, ← sub_mul]

theorem tracePoly_correct_three_sub_eq [DecidableEq (S × I)]
    (J K J₀ K₀ : Jet (S × I)) (a : ℝ)
    (hSecond : ∀ j k, (∑ u, (J.second 3 u u j k - J₀.second 3 u u j k)) =
      ∑ u, (K.second 3 u u j k - K₀.second 3 u u j k))
    (hFirst : ∀ j, (∑ u, (J.first 3 u u j - J₀.first 3 u u j)) =
      ∑ u, (K.first 3 u u j - K₀.first 3 u u j))
    (hPotential : (∑ u, (J.potential 2 u u - J₀.potential 2 u u)) =
      ∑ u, (K.potential 2 u u - K₀.potential 2 u u)) :
    tracePoly (applyRows J.correct 3 (scalarId a) - applyRows J₀.correct 3 (scalarId a)) =
      tracePoly (applyRows K.correct 3 (scalarId a) - applyRows K₀.correct 3 (scalarId a)) := by
  simp only [tracePoly_correct_three_sub, hSecond, hFirst, hPotential]

theorem trace_potential_sub_eq_of_traceless_colour {R : Type*} [Fintype R]
    (J K J₀ K₀ : Jet (S × I)) (common : I → I → Poly)
    (spinJ spinK : R → S → S → Poly) (colour : R → I → I → Poly)
    (hColour : ∀ r, ∑ i, colour r i i = 0)
    (hJ : ∀ s i, J.potential 2 (s, i) (s, i) - J₀.potential 2 (s, i) (s, i) =
      common i i + ∑ r, spinJ r s s * colour r i i)
    (hK : ∀ s i, K.potential 2 (s, i) (s, i) - K₀.potential 2 (s, i) (s, i) =
      common i i + ∑ r, spinK r s s * colour r i i) :
    (∑ u, (J.potential 2 u u - J₀.potential 2 u u)) =
      ∑ u, (K.potential 2 u u - K₀.potential 2 u u) := by
  have hSum (spin : R → S → S → Poly) (s : S) :
      (∑ i : I, (common i i + ∑ r, spin r s s * colour r i i)) = ∑ i : I, common i i := by
    have hMixed : (∑ i : I, ∑ r, spin r s s * colour r i i) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro r _
      rw [← Finset.mul_sum, hColour r, mul_zero]
    rw [Finset.sum_add_distrib, hMixed, add_zero]
  simp only [Fintype.sum_prod_type, hJ, hK, hSum]

#print axioms tracePoly_correct_three
#print axioms tracePoly_correct_three_sub_eq
#print axioms trace_potential_sub_eq_of_traceless_colour

end Knot036.Gaussian

end
