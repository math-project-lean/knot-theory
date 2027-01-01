import TwistedMatrix
import SpinDerivative
import SpinAlgebra

noncomputable section

open Filter
open Topology
open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

def ColourZero (L : FlatOp) : Prop :=
  ∀ s t : Fin 4, ∑ a : Fin 3, fibreMatrix L (s, a) (t, a) = 0

namespace ColourZero

variable {L M : FlatOp}

theorem zero : ColourZero (0 : FlatOp) := by
  intro s t
  simp [fibreMatrix_zero]

theorem add (hL : ColourZero L) (hM : ColourZero M) : ColourZero (L + M) := by
  intro s t
  simp only [fibreMatrix_add, Matrix.add_apply, Finset.sum_add_distrib, hL s t, hM s t, add_zero]

theorem sub (hL : ColourZero L) (hM : ColourZero M) : ColourZero (L - M) := by
  intro s t
  simp only [fibreMatrix_sub, Matrix.sub_apply, Finset.sum_sub_distrib, hL s t, hM s t, sub_zero]

theorem smul (hL : ColourZero L) (r : ℝ) : ColourZero (r • L) := by
  intro s t
  simp only [fibreMatrix_smul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hL s t, mul_zero]

theorem sum {ι : Type*} (s : Finset ι) (F : ι → FlatOp) (h : ∀ i ∈ s, ColourZero (F i)) :
    ColourZero (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ColourZero.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem deriv (F : Plane → FlatOp) (z v : Plane) (h : DifferentiableAt ℝ F z)
    (hF : ∀ᶠ y in 𝓝 z, ColourZero (F y)) : ColourZero (fderiv ℝ F z v) := by
  intro s t
  let f (a : Fin 3) (y : Plane) := fibreMatrix (F y) (s, a) (t, a)
  have hd : ∀ a ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ (f a) z := by
    intro a _
    simpa only [f, Function.comp_def, fibre_entry_apply] using
      ((fibre_entry (s, a) (t, a)).hasFDerivAt.comp z h.hasFDerivAt).differentiableAt
  have hzero : (fun y => ∑ a, f a y) =ᶠ[𝓝 z] (fun _ : Plane => (0 : ℝ)) :=
    hF.mono fun y hy => hy s t
  calc
    (∑ a : Fin 3, fibreMatrix (fderiv ℝ F z v) (s, a) (t, a)) =
        ∑ a, fderiv ℝ (f a) z v := by simp only [f, fibre_deriv F z v h]
    _ = fderiv ℝ (fun y => ∑ a, f a y) z v := by
      rw [fderiv_fun_sum hd, ContinuousLinearMap.sum_apply]
    _ = 0 := by simp [hzero.fderiv_eq (𝕜 := ℝ)]

theorem deriv_on (F : Plane → FlatOp) (U : Set Plane) (hU : IsOpen U) (z v : Plane) (hz : z ∈ U)
    (h : DifferentiableAt ℝ F z) (hF : ∀ y ∈ U, ColourZero (F y)) :
    ColourZero (fderiv ℝ F z v) :=
  deriv F z v h ((hU.eventually_mem hz).mono hF)

theorem spin_mul_spread {D : FlatOp} {K : ColOp} (hD : IsSpin D) (hK : K.adjoint = -K) :
    ColourZero (D * spread K) := by
  obtain ⟨P, hP⟩ := hD
  have htranspose : (colourMatrix K)ᵀ = -colourMatrix K := by
    rw [← colourMatrix_adjoint, hK, colourMatrix_neg]
  have hdiag (a : Fin 3) : colourMatrix K a a = 0 := by
    have ha := congrArg (fun T : Hue => T a a) htranspose
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at ha
    linarith
  intro s t
  simp [fibreMatrix_mul, hP, fibreMatrix_spread, ← Matrix.mul_kronecker_mul, Matrix.kronecker_apply,
    hdiag]

private theorem mul_spin_entry (V : Band) (P : Spin)
    (s t : Fin 4) (a b : Fin 3) :
    (V * (P ⊗ₖ (1 : Hue))) (s, a) (t, b) = ∑ r : Fin 4, V (s, a) (r, b) * P r t := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_eq_single b]
  · simp [Matrix.kronecker_apply, Matrix.one_apply]
  · intro k hk
    simp [Matrix.kronecker_apply, Matrix.one_apply, hk]

private theorem spin_mul_entry (V : Band) (P : Spin)
    (s t : Fin 4) (a b : Fin 3) :
    ((P ⊗ₖ (1 : Hue)) * V) (s, a) (t, b) = ∑ r : Fin 4, P s r * V (r, a) (t, b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_eq_single a]
  · simp [Matrix.kronecker_apply, Matrix.one_apply]
  · intro k hk
    simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hk]

theorem mul_spin (hL : ColourZero L) (hM : IsSpin M) : ColourZero (L * M) := by
  obtain ⟨P, hP⟩ := hM
  intro s t
  simp only [fibreMatrix_mul, hP, mul_spin_entry]
  rw [Finset.sum_comm]
  unfold ColourZero at hL
  simp only [← Finset.sum_mul, hL, zero_mul, Finset.sum_const_zero]

theorem spin_mul (hL : ColourZero L) (hM : IsSpin M) : ColourZero (M * L) := by
  obtain ⟨P, hP⟩ := hM
  intro s t
  simp only [fibreMatrix_mul, hP, spin_mul_entry]
  rw [Finset.sum_comm]
  unfold ColourZero at hL
  simp only [← Finset.mul_sum, hL, mul_zero, Finset.sum_const_zero]

end ColourZero

#print axioms ColourZero
#print axioms ColourZero.zero
#print axioms ColourZero.add
#print axioms ColourZero.sub
#print axioms ColourZero.smul
#print axioms ColourZero.sum
#print axioms ColourZero.deriv
#print axioms ColourZero.deriv_on
#print axioms ColourZero.spin_mul_spread
#print axioms ColourZero.mul_spin
#print axioms ColourZero.spin_mul

end Knot036.Chart
