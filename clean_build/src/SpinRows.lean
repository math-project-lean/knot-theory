import TwistTrace

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {S I : Type*}

private theorem spin_grad_add (j : Fin 4) (p q : Poly) :
    grad j (p + q) = grad j p + grad j q := by
  simp only [grad, map_add, mul_add, smul_add]
  abel

private theorem spin_grad_smul (j : Fin 4) (r : ℝ) (p : Poly) :
    grad j (r • p) = r • grad j p := by
  simp only [grad, Derivation.map_smul, Algebra.mul_smul_comm, smul_sub]
  rw [smul_comm (1 / 2 : ℝ) r]

def spinOperator (J : Jet S) (s t : S) : Poly →ₗ[ℝ] Poly where
  toFun p :=
    (-(2 : ℝ)) • (∑ a, ∑ b, J.second 1 s t a b * grad a (grad b p)) +
    (2 : ℝ) • (∑ a, J.first 1 s t a * grad a p) +
    (2 : ℝ) • (J.potential 0 s t * p)
  map_add' p q := by
    simp only [spin_grad_add, mul_add, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r p := by
    simp only [RingHom.id_apply, spin_grad_smul, Algebra.mul_smul_comm, ← Finset.smul_sum,
      smul_add, smul_comm (-(2 : ℝ)) r, smul_comm (2 : ℝ) r]

theorem spinOperator_apply (J : Jet S) (s t : S) (p : Poly) :
    spinOperator J s t p =
      (-(2 : ℝ)) • (∑ a, ∑ b, J.second 1 s t a b * grad a (grad b p)) +
      (2 : ℝ) • (∑ a, J.first 1 s t a * grad a p) +
      (2 : ℝ) • (J.potential 0 s t * p) := rfl

variable [Fintype S] [Fintype I]

theorem base_spin_rows [DecidableEq I] (J : Jet S) (J₀ : Jet (S × I))
    (hsecond : ∀ (s t : S) (i j : I) (a b : Fin 4),
      J₀.second 1 (s, i) (t, j) a b = if i = j then J.second 1 s t a b else 0)
    (hfirst : ∀ (s t : S) (i j : I) (a : Fin 4),
      J₀.first 1 (s, i) (t, j) a = if i = j then J.first 1 s t a else 0)
    (hpotential : ∀ (s t : S) (i j : I),
      J₀.potential 0 (s, i) (t, j) = if i = j then J.potential 0 s t else 0)
    (K : KernelMatrix (S × I)) :
    applyRows J₀.correct 1 K = spinAct (spinOperator J) K := by
  funext u v
  obtain ⟨s, i⟩ := u
  simp only [applyRows, Jet.correct, Fintype.sum_prod_type, spinAct, Prod.fst, Prod.snd,
    Nat.one_ne_zero, if_false, Nat.sub_self]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_eq_single i]
  · simp [hsecond, hfirst, hpotential, spinOperator_apply]
  · intro j hji
    simp [hsecond, hfirst, hpotential, Ne.symm hji]

theorem twist_rows [DecidableEq S] (J' J₀ : Jet (S × I)) (A : Fin 4 → I → I → Poly)
    (V : S × I → S × I → ℝ) (Q : I → I → (Poly →ₗ[ℝ] Poly))
    (hq : ∀ (i j : I) (p : Poly), Q i j p = (2 : ℝ) • ∑ k, A k i j * grad k p)
    (hsecond : ∀ (u v : S × I) (a b : Fin 4), J'.second 1 u v a b = J₀.second 1 u v a b)
    (hfirst : ∀ (s t : S) (i j : I) (k : Fin 4),
      J'.first 1 (s, i) (t, j) k - J₀.first 1 (s, i) (t, j) k =
        if s = t then A k i j else 0)
    (hpotential : ∀ u v : S × I,
      J'.potential 0 u v - J₀.potential 0 u v = MvPolynomial.C (V u v))
    (K : KernelMatrix (S × I)) :
    applyRows J'.correct 1 K = applyRows J₀.correct 1 K + colourAct Q K + (2 : ℝ) • leftReal V K := by
  funext u v
  obtain ⟨s, i⟩ := u
  let row (J : Jet (S × I)) (w : S × I) : Poly :=
    (-(2 : ℝ)) • (∑ a, ∑ b, J.second 1 (s, i) w a b * grad a (grad b (K w v))) +
    (2 : ℝ) • (∑ k, J.first 1 (s, i) w k * grad k (K w v)) +
    (2 : ℝ) • (J.potential 0 (s, i) w * K w v)
  let F (w : S × I) (k : Fin 4) : Poly :=
    (if s = w.1 then A k i w.2 else 0) * grad k (K w v)
  have hFirst (w : S × I) (k : Fin 4) : J'.first 1 (s, i) w k =
      J₀.first 1 (s, i) w k + (if s = w.1 then A k i w.2 else 0) :=
    ((sub_eq_iff_eq_add).mp (hfirst s w.1 i w.2 k)).trans (add_comm _ _)
  have hPot (w : S × I) : J'.potential 0 (s, i) w =
      J₀.potential 0 (s, i) w + MvPolynomial.C (V (s, i) w) :=
    ((sub_eq_iff_eq_add).mp (hpotential (s, i) w)).trans (add_comm _ _)
  have hRow (w : S × I) :
      row J' w = row J₀ w + (2 : ℝ) • (∑ k, F w k) +
        (2 : ℝ) • (MvPolynomial.C (V (s, i) w) * K w v) := by
    simp only [row, F, hsecond, hFirst, hPot, add_mul, Finset.sum_add_distrib, smul_add]
    abel
  have hColour : (∑ w : S × I, (2 : ℝ) • (∑ k, F w k)) =
      ∑ j, Q i j (K (s, j) v) := by
    simp only [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single s]
    · apply Finset.sum_congr rfl
      intro j _
      simp [hq, F]
    · intro t hts
      simp [F, Ne.symm hts]
  have hScalar :
      (∑ w, (2 : ℝ) • (MvPolynomial.C (V (s, i) w) * K w v)) =
        (2 : ℝ) • ∑ w, MvPolynomial.C (V (s, i) w) * K w v :=
    by rw [Finset.smul_sum]
  have hTotal : (∑ w, row J' w) =
      ∑ w, (row J₀ w + (2 : ℝ) • (∑ k, F w k) +
        (2 : ℝ) • (MvPolynomial.C (V (s, i) w) * K w v)) :=
    Finset.sum_congr rfl (fun w _ => hRow w)
  simp only [Finset.sum_add_distrib] at hTotal
  rw [hColour, hScalar] at hTotal
  simpa only [row, applyRows, Jet.correct, Nat.one_ne_zero, if_false, Nat.sub_self,
    Pi.add_apply, Pi.smul_apply, colourAct, leftReal, Prod.snd] using hTotal

#print axioms spinOperator
#print axioms spinOperator_apply
#print axioms base_spin_rows
#print axioms twist_rows

end Knot036.Gaussian
end
