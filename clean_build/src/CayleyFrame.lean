import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open scoped ContDiff RealInnerProductSpace

namespace Knot036.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def cayley (P : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.inverse (1 - P) * (1 + P)

theorem cayley_zero : cayley (0 : E →L[ℝ] E) = 1 := by
  rw [cayley, sub_zero, add_zero, mul_one]
  exact ContinuousLinearMap.inverse_id

private theorem minus_invertible (P : E →L[ℝ] E) (h : P.adjoint = -P) :
    (1 - P).IsInvertible := by
  let A : E →L[ℝ] E := 1 - P
  have hDiag (x : E) : inner ℝ (P x) x = 0 := by
    have hi := ContinuousLinearMap.adjoint_inner_right P x x
    rw [h, ContinuousLinearMap.neg_apply, inner_neg_right, ← real_inner_comm x (P x)] at hi
    linarith
  have hZero (x : E) (hx : A x = 0) : x = 0 := by
    have hi := congrArg (fun y : E => inner ℝ y x) hx
    change inner ℝ (x - P x) x = inner ℝ 0 x at hi
    rw [inner_sub_left, inner_zero_left, hDiag, sub_zero] at hi
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp hi
  have hInj : Function.Injective A := by
    intro x y hxy
    exact sub_eq_zero.mp (hZero (x - y) (by rw [map_sub, hxy, sub_self]))
  have hSurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hInj
  let hKer : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr hInj
  let hRange : A.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  exact ⟨ContinuousLinearEquiv.ofBijective A hKer hRange,
    ContinuousLinearEquiv.coe_ofBijective A hKer hRange⟩

theorem cayley_left (P : E →L[ℝ] E) (h : P.adjoint = -P) :
    (1 - P) * cayley P = 1 + P := by
  have hInv : (1 - P) * (1 - P : E →L[ℝ] E).inverse = 1 :=
    (minus_invertible P h).self_comp_inverse
  rw [cayley, ← mul_assoc, hInv, one_mul]

theorem cayley_ortho (P : E →L[ℝ] E) (h : P.adjoint = -P) :
    (cayley P).adjoint * cayley P = 1 ∧ cayley P * (cayley P).adjoint = 1 := by
  let A : E →L[ℝ] E := 1 - P
  let B : E →L[ℝ] E := 1 + P
  let Q : E →L[ℝ] E := cayley P
  have hInv := minus_invertible P h
  have hLeftInv : A * A.inverse = 1 := hInv.self_comp_inverse
  have hRightInv : A.inverse * A = 1 := hInv.inverse_comp_self
  have hComm : B * A = A * B := by
    dsimp [A, B]
    noncomm_ring
  have hLeft : A * Q = B := cayley_left P h
  have hRight : Q * A = B := by
    change (A.inverse * B) * A = B
    rw [mul_assoc, hComm, ← mul_assoc, hRightInv, one_mul]
  have hStarA : star A = B := by
    dsimp [A, B]
    rw [star_sub, star_one, ContinuousLinearMap.star_eq_adjoint, h, sub_neg_eq_add]
  have hStarB : star B = A := by rw [← hStarA, star_star]
  have hRevLeft : star Q * B = A := by
    simpa only [star_mul, hStarA, hStarB] using congrArg star hLeft
  have hRevRight : B * star Q = A := by
    simpa only [star_mul, hStarA, hStarB] using congrArg star hRight
  have hQR : (star Q * Q) * A = A := by rw [mul_assoc, hRight, hRevLeft]
  have hQL : A * (Q * star Q) = A := by rw [← mul_assoc, hLeft, hRevRight]
  change star Q * Q = 1 ∧ Q * star Q = 1
  constructor
  · calc
      star Q * Q = ((star Q * Q) * A) * A.inverse := by
        rw [mul_assoc, hLeftInv, mul_one]
      _ = 1 := by rw [hQR, hLeftInv]
  · calc
      Q * star Q = A.inverse * (A * (Q * star Q)) := by
        rw [← mul_assoc, hRightInv, one_mul]
      _ = 1 := by rw [hQL, hRightInv]

theorem cayley_smooth (P : Plane → E →L[ℝ] E) (hp : ContDiff ℝ ∞ P)
    (hs : ∀ x, (P x).adjoint = -P x) : ContDiff ℝ ∞ (fun x => cayley (P x)) := by
  have hMinus : ContDiff ℝ ∞ (fun x => (1 : E →L[ℝ] E) - P x) := contDiff_const.sub hp
  have hPlus : ContDiff ℝ ∞ (fun x => (1 : E →L[ℝ] E) + P x) := contDiff_const.add hp
  have hInverse : ContDiff ℝ ∞ (fun x => ContinuousLinearMap.inverse (1 - P x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (minus_invertible (P x) (hs x)).contDiffAt_map_inverse.comp x hMinus.contDiffAt
  exact hInverse.mul hPlus

#print axioms cayley_zero
#print axioms cayley_left
#print axioms cayley_ortho
#print axioms cayley_smooth

end Knot036.Chart
