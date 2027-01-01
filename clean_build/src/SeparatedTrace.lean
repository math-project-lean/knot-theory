import JetCorrection

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {S I : Type*}

def tracePoly [Fintype S] [Fintype I] (K : S × I → S × I → Poly) : Poly :=
  ∑ u, K u u

def spinLift (A : S → S → Poly) (u v : S × I) : Poly := by
  classical
  exact if u.2 = v.2 then A u.1 v.1 else 0

def constLift (V : S × I → S × I → ℝ) (u v : S × I) : Poly :=
  MvPolynomial.C (V u v)

def leftReal [Fintype S] [Fintype I] (V : S × I → S × I → ℝ)
    (K : S × I → S × I → Poly) (u v : S × I) : Poly :=
  ∑ w, MvPolynomial.C (V u w) * K w v

def spinAct [Fintype S] (P : S → S → (Poly →ₗ[ℝ] Poly))
    (K : S × I → S × I → Poly) (u v : S × I) : Poly :=
  ∑ t, P u.1 t (K (t, u.2) v)

def colourAct [Fintype I] (Q : I → I → (Poly →ₗ[ℝ] Poly))
    (K : S × I → S × I → Poly) (u v : S × I) : Poly :=
  ∑ j, Q u.2 j (K (u.1, j) v)

variable [Fintype S] [Fintype I]

theorem tracePoly_add (K L : S × I → S × I → Poly) :
    tracePoly (K + L) = tracePoly K + tracePoly L := by
  simp only [tracePoly, Pi.add_apply, Finset.sum_add_distrib]

theorem tracePoly_sub (K L : S × I → S × I → Poly) :
    tracePoly (K - L) = tracePoly K - tracePoly L := by
  simp only [tracePoly, Pi.sub_apply, Finset.sum_sub_distrib]

theorem tracePoly_smul (r : ℝ) (K : S × I → S × I → Poly) :
    tracePoly (r • K) = r • tracePoly K := by
  simp only [tracePoly, Pi.smul_apply, Finset.smul_sum]

theorem spinAct_sub (P : S → S → (Poly →ₗ[ℝ] Poly)) (K L : S × I → S × I → Poly) :
    spinAct P (K - L) = spinAct P K - spinAct P L := by
  funext u v
  simp only [spinAct, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem colourAct_sub (Q : I → I → (Poly →ₗ[ℝ] Poly)) (K L : S × I → S × I → Poly) :
    colourAct Q (K - L) = colourAct Q K - colourAct Q L := by
  funext u v
  simp only [colourAct, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem leftReal_sub (V : S × I → S × I → ℝ) (K L : S × I → S × I → Poly) :
    leftReal V (K - L) = leftReal V K - leftReal V L := by
  funext u v
  simp only [leftReal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem tracePoly_spinAct_constLift (P : S → S → (Poly →ₗ[ℝ] Poly))
    (V : S × I → S × I → ℝ) (hV : ∀ s t, ∑ i, V (s, i) (t, i) = 0) :
    tracePoly (spinAct P (constLift V)) = 0 := by
  simp only [tracePoly, Fintype.sum_prod_type, spinAct, constLift]
  apply Finset.sum_eq_zero
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [← map_sum (P s t), ← map_sum (MvPolynomial.C : ℝ →+* Poly)]
  simp only [hV t s, map_zero]

theorem tracePoly_colourAct_constLift (Q : I → I → (Poly →ₗ[ℝ] Poly))
    (V : S × I → S × I → ℝ) (hV : ∀ i j, ∑ s, V (s, i) (s, j) = 0) :
    tracePoly (colourAct Q (constLift V)) = 0 := by
  simp only [tracePoly, Fintype.sum_prod_type, colourAct, constLift]
  rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset I))]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset I))]
  apply Finset.sum_eq_zero
  intro j _
  rw [← map_sum (Q i j), ← map_sum (MvPolynomial.C : ℝ →+* Poly)]
  simp only [hV j i, map_zero]

theorem tracePoly_colourAct_spinLift (Q : I → I → (Poly →ₗ[ℝ] Poly)) (A : S → S → Poly)
    (hQ : ∀ p : Poly, ∑ i, Q i i p = 0) :
    tracePoly (colourAct Q (spinLift A)) = 0 := by
  classical
  simp only [tracePoly, Fintype.sum_prod_type, colourAct]
  apply Finset.sum_eq_zero
  intro s _
  calc
    (∑ i : I, ∑ j : I, Q i j (spinLift A (s, j) (s, i))) =
        ∑ i : I, Q i i (A s s) := by
      apply Finset.sum_congr rfl
      intro i _
      refine (Fintype.sum_eq_single i ?_).trans ?_
      · intro j hji
        simp [spinLift, hji]
      · simp [spinLift]
    _ = 0 := hQ (A s s)

theorem tracePoly_leftReal_spinLift (V : S × I → S × I → ℝ) (A : S → S → Poly)
    (hV : ∀ s t, ∑ i, V (s, i) (t, i) = 0) :
    tracePoly (leftReal V (spinLift A)) = 0 := by
  classical
  calc
    tracePoly (leftReal V (spinLift A)) =
        ∑ s : S, ∑ i : I, ∑ t : S, MvPolynomial.C (V (s, i) (t, i)) * A t s := by
      simp only [tracePoly, leftReal, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      refine (Fintype.sum_eq_single i ?_).trans ?_
      · intro j hji
        simp [spinLift, hji]
      · simp [spinLift]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      rw [← Finset.sum_mul, ← map_sum (MvPolynomial.C : ℝ →+* Poly)]
      simp only [hV s t, map_zero, zero_mul]

theorem tracePoly_leftReal_constLift (V : S × I → S × I → ℝ) :
    tracePoly (leftReal V (constLift V)) = MvPolynomial.C (∑ u, ∑ v, V u v * V v u) := by
  simp only [tracePoly, leftReal, constLift, map_sum, map_mul]

#print axioms tracePoly
#print axioms spinLift
#print axioms constLift
#print axioms leftReal
#print axioms spinAct
#print axioms colourAct
#print axioms tracePoly_add
#print axioms tracePoly_sub
#print axioms tracePoly_smul
#print axioms spinAct_sub
#print axioms colourAct_sub
#print axioms leftReal_sub
#print axioms tracePoly_spinAct_constLift
#print axioms tracePoly_colourAct_constLift
#print axioms tracePoly_colourAct_spinLift
#print axioms tracePoly_leftReal_spinLift
#print axioms tracePoly_leftReal_constLift

end Knot036.Gaussian

end
