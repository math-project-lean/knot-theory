import SpinRows

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

variable {S I : Type*}

def spinZero (J : Jet S) (s t : S) : Poly →ₗ[ℝ] Poly :=
  let base : Jet S := {
    second := fun _ => J.second 0
    first := fun _ => J.first 0
    potential := fun _ _ _ => 0 }
  (spinOperator base s t).copy
    (fun p => (-(2 : ℝ)) • (∑ a, ∑ b, J.second 0 s t a b * grad a (grad b p)) +
      (2 : ℝ) • (∑ a, J.first 0 s t a * grad a p))
    (by
      funext p
      simp only [spinOperator_apply, base, zero_mul, smul_zero, add_zero])

private theorem spinZero_apply (J : Jet S) (s t : S) (p : Poly) :
    spinZero J s t p =
      (-(2 : ℝ)) • (∑ a, ∑ b, J.second 0 s t a b * grad a (grad b p)) +
      (2 : ℝ) • (∑ a, J.first 0 s t a * grad a p) := rfl

variable [Fintype S] [Fintype I] [DecidableEq I]

theorem zero_spin_rows (J : Jet S) (J₀ : Jet (S × I))
    (hsecond : ∀ (s t : S) (i j : I) (a b : Fin 4),
      J₀.second 0 (s, i) (t, j) a b = if i = j then J.second 0 s t a b else 0)
    (hfirst : ∀ (s t : S) (i j : I) (a : Fin 4),
      J₀.first 0 (s, i) (t, j) a = if i = j then J.first 0 s t a else 0)
    (K : KernelMatrix (S × I)) :
    applyRows J₀.correct 0 K = spinAct (spinZero J) K := by
  funext u v
  obtain ⟨s, i⟩ := u
  simp only [applyRows, Jet.correct, Fintype.sum_prod_type, spinAct, Prod.fst, Prod.snd,
    ite_true, add_zero]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_eq_single i]
  · simp [hsecond, hfirst, spinZero_apply]
  · intro j hji
    simp [hsecond, hfirst, Ne.symm hji]

theorem zero_rows_congr {T : Type*} [Fintype T] (J K : Jet T)
    (h2 : J.second 0 = K.second 0) (h1 : J.first 0 = K.first 0) (W : KernelMatrix T) :
    applyRows J.correct 0 W = applyRows K.correct 0 W := by
  funext u v
  simp only [applyRows, Jet.correct, ite_true, add_zero, h2, h1]

#print axioms spinZero
#print axioms zero_spin_rows
#print axioms zero_rows_congr

end Knot036.Gaussian
end
