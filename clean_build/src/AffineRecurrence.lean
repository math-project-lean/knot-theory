import TwistTrace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

open Finset
open scoped BigOperators

namespace Knot036.Gaussian

namespace matrixSolved

variable {I : Type*} [DecidableEq I] {L : Corrections I} {a : ℝ} {U : ℕ → KernelMatrix I}

private theorem recurrence (h : matrixSolved L a U) (m : ℕ) (hm : m ≤ 5) :
    mt m (U m) + ∑ j ∈ range m, applyRows L (m - j - 1) (U j) = 0 := by
  funext i j
  have he := congrFun ((h j).2 m hm) i
  simpa only [mt, applyRows, vectorTransport, Pi.add_apply, Pi.zero_apply, Finset.sum_apply] using he

theorem first_eq (h : matrixSolved L a U) :
    mt 1 (U 1) = -applyRows L 0 (scalarId a) := by
  have he := eq_neg_of_add_eq_zero_left (recurrence h 1 (by decide))
  norm_num [Finset.sum_range_succ, h.initial_eq] at he
  exact he.trans (by abel)

theorem second_eq (h : matrixSolved L a U) :
    mt 2 (U 2) = -(applyRows L 1 (scalarId a) + applyRows L 0 (U 1)) := by
  have he := eq_neg_of_add_eq_zero_left (recurrence h 2 (by decide))
  norm_num [Finset.sum_range_succ, h.initial_eq] at he
  exact he.trans (by abel)

theorem third_eq (h : matrixSolved L a U) :
    mt 3 (U 3) = -(applyRows L 2 (scalarId a) + applyRows L 1 (U 1) + applyRows L 0 (U 2)) := by
  have he := eq_neg_of_add_eq_zero_left (recurrence h 3 (by decide))
  norm_num [Finset.sum_range_succ, h.initial_eq] at he
  exact he.trans (by abel)

theorem fourth_eq (h : matrixSolved L a U) :
    mt 4 (U 4) =
      -(applyRows L 3 (scalarId a) + applyRows L 2 (U 1) + applyRows L 1 (U 2) + applyRows L 0 (U 3)) := by
  have he := eq_neg_of_add_eq_zero_left (recurrence h 4 (by decide))
  norm_num [Finset.sum_range_succ, h.initial_eq] at he
  exact he.trans (by abel)

end matrixSolved

variable {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
  {P : S → S → (Poly →ₗ[ℝ] Poly)} {Q : C → C → (Poly →ₗ[ℝ] Poly)}
  {V : S × C → S × C → ℝ} {L L₀ : Corrections (S × C)}

theorem Separated.iterate_affine (d : Separated P Q V L L₀) (a : ℝ)
    (U U₀ : KernelMatrix (S × C)) (he : U = U₀ - a • constLift V)
    (hp : ∃ W, U₀ = spinLift W) :
    tracePoly (applyRows L 1 U - applyRows L₀ 1 U₀) =
      -((2 * a) • (MvPolynomial.C (squareSum V) : Poly)) := by
  obtain ⟨W, hw⟩ := hp
  rw [d.twisted, d.base, he, hw, spinAct_sub, colourAct_sub, leftReal_sub, spinAct_smul,
    colourAct_smul, leftReal_smul]
  simp only [tracePoly_sub, tracePoly_add, tracePoly_smul, tracePoly_spinAct_constLift P V d.colour,
    tracePoly_colourAct_constLift Q V d.spin, tracePoly_colourAct_spinLift Q W d.traceless,
    tracePoly_leftReal_spinLift V W d.colour, tracePoly_leftReal_constLift,
    smul_zero, sub_zero, add_zero, zero_sub, smul_neg, smul_smul, squareSum]
  abel

theorem Separated.two_affine (d : Separated P Q V L L₀) {a : ℝ}
    {U U₀ : ℕ → KernelMatrix (S × C)}
    (h : matrixSolved L a U) (h₀ : matrixSolved L₀ a U₀)
    (hfirst : ∀ K, applyRows L 0 K = applyRows L₀ 0 K) :
    U 2 = U₀ 2 - a • constLift V := by
  have hOne : U 1 = U₀ 1 := by
    apply mt_injective 1 (by decide)
    rw [h.first_eq, h₀.first_eq, hfirst]
  have hTwo := h.second_eq
  have hTwo₀ := h₀.second_eq
  rw [d.twisted, colourAct_scalar Q a d.radial, add_zero, leftReal_scalar, smul_smul,
    hOne, hfirst (U₀ 1)] at hTwo
  rw [d.base] at hTwo₀
  apply mt_injective 2 (by decide)
  rw [mt_sub, mt_const, hTwo, hTwo₀]
  abel

#print axioms matrixSolved.first_eq
#print axioms matrixSolved.second_eq
#print axioms matrixSolved.third_eq
#print axioms matrixSolved.fourth_eq
#print axioms Separated.iterate_affine
#print axioms Separated.two_affine

end Knot036.Gaussian
