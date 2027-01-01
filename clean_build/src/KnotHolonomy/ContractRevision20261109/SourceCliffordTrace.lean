import KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
Finite Clifford calculations for the specified oriented SOURCE local model.

The first two spinor coordinates have Gamma=+1 (S-), the last two Gamma=-1
(S+). The four displayed matrices satisfy c_i c_j+c_j c_i=-2 delta_ij and
Gamma=c1*c2*c3*c4. The chosen normal spin lift acts positively on (e3,e4).
Only finite matrix/algebraic statements are asserted. Identifying this model
with the actual ASD symbol, connection, heat recursion and Gaussian integrals
remains a separate same-object obligation.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open scoped BigOperators Matrix
open Finset

namespace KnotHolonomy.ContractRevision20261109.SourceCliffordTrace

open SourceHeatFourierBridge

abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ
abbrev PlusMatrix := Matrix (Fin 2) (Fin 2) ℂ

def c1 : SpinMatrix := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]
def c2 : SpinMatrix :=
  !![0, 0, 0, Complex.I; 0, 0, Complex.I, 0;
     0, Complex.I, 0, 0; Complex.I, 0, 0, 0]
def c3 : SpinMatrix := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
def c4 : SpinMatrix :=
  !![0, 0, Complex.I, 0; 0, 0, 0, -Complex.I;
     Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0]

def clifford : Fin 4 → SpinMatrix := ![c1, c2, c3, c4]
def gamma : SpinMatrix := c1 * c2 * c3 * c4

/-- Ordered pairs are 12,13,14,23,24,34, in the actual oriented frame. -/
def bivector : Fin 6 → SpinMatrix :=
  ![c1 * c2, c1 * c3, c1 * c4, c2 * c3, c2 * c4, c3 * c4]

/-- The negative chirality block, with the order of its basis fixed explicitly. -/
def plusIndex : Fin 2 → Fin 4 := ![2, 3]
def spinPlus (M : SpinMatrix) : PlusMatrix := !![M 2 2, M 2 3; M 3 2, M 3 3]

theorem spinPlus_apply (M : SpinMatrix) (i j : Fin 2) :
    spinPlus M i j = M (plusIndex i) (plusIndex j) := by
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 800000 in
theorem clifford_relations (i j : Fin 4) :
    clifford i * clifford j + clifford j * clifford i =
      if i = j then (-2 : ℂ) • (1 : SpinMatrix) else 0 := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, c1, c2, c3, c4, Matrix.mul_apply, Fin.sum_univ_succ]

theorem gamma_diagonal :
    gamma = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gamma, c1, c2, c3, c4, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
theorem bivector_matrices : bivector =
    ![!![0, Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, -Complex.I, 0],
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
      !![Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0; 0, 0, -Complex.I, 0; 0, 0, 0, Complex.I],
      !![-Complex.I, 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, -Complex.I, 0; 0, 0, 0, Complex.I],
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
      !![0, -Complex.I, 0, 0; -Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, -Complex.I, 0]] := by
  funext p
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [bivector, c1, c2, c3, c4, Matrix.mul_apply, Fin.sum_univ_succ]

theorem spinPlus_gamma : spinPlus gamma = -(1 : PlusMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinPlus, plusIndex, gamma_diagonal]

theorem spinPlus_c12_eq_c34 : spinPlus (bivector 0) = spinPlus (bivector 5) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinPlus, plusIndex, bivector, c1, c2, c3, c4,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- h=cos(theta/2), s=sin(theta/2); the positive normal lift is h+s*c34. -/
def spinLift (h s : ℂ) : SpinMatrix := h • 1 + s • bivector 5

theorem spinLift_matrix (h s : ℂ) : spinLift h s =
    !![h, -(s * Complex.I), 0, 0; -(s * Complex.I), h, 0, 0;
       0, 0, h, -(s * Complex.I); 0, 0, -(s * Complex.I), h] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinLift, bivector_matrices, Matrix.one_apply]

theorem trace_gamma_spinLift (h s : ℂ) : Matrix.trace (gamma * spinLift h s) = 0 := by
  norm_num [gamma_diagonal, spinLift_matrix,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- This includes trace-zero for c34 and for all four mixed tangent-normal pairs. -/
theorem trace_gamma_spinLift_bivector (h s : ℂ) (p : Fin 6) :
    Matrix.trace (gamma * spinLift h s * bivector p) = if p = 0 then 4 * s else 0 := by
  fin_cases p <;>
    norm_num [gamma_diagonal, spinLift_matrix, bivector_matrices,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  ring_nf
  simp [Complex.I_sq]

theorem trace_plus_spinLift (h s : ℂ) : Matrix.trace (spinPlus (spinLift h s)) = 2 * h := by
  norm_num [spinPlus, spinLift_matrix,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  ring

/-- Both c12 and c34 restrict to the same S+ action, with trace -2*s. -/
theorem trace_plus_spinLift_bivector (h s : ℂ) (p : Fin 6) :
    Matrix.trace (spinPlus (spinLift h s) * spinPlus (bivector p)) =
      if p = 0 ∨ p = 5 then -2 * s else 0 := by
  fin_cases p <;>
    norm_num [spinPlus, spinLift_matrix, bivector_matrices,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem spinLift_inverse_product (h s : ℂ) :
    spinLift h s * spinLift h (-s) = (h ^ 2 + s ^ 2) • (1 : SpinMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinLift_matrix, Matrix.mul_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- The normal lift sends e3 towards e4, fixing the orientation sign. -/
theorem spinLift_c3_conjugation (h s : ℂ) :
    spinLift h s * c3 * spinLift h (-s) =
      (h ^ 2 - s ^ 2) • c3 + (2 * h * s) • c4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinLift_matrix, c3, c4, Matrix.mul_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem spinLift_c4_conjugation (h s : ℂ) :
    spinLift h s * c4 * spinLift h (-s) =
      -(2 * h * s) • c3 + (h ^ 2 - s ^ 2) • c4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinLift_matrix, c3, c4, Matrix.mul_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

theorem spinLift_tangent_commutes (h s : ℂ) :
    spinLift h s * c1 = c1 * spinLift h s ∧ spinLift h s * c2 = c2 * spinLift h s := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spinLift_matrix, c1, c2, Matrix.mul_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem half_cos_sub_sq (theta : ℝ) :
    (Real.cos (theta / 2) : ℂ) ^ 2 - (Real.sin (theta / 2) : ℂ) ^ 2 =
      (Real.cos theta : ℂ) := by
  have h : Real.cos (theta / 2) ^ 2 - Real.sin (theta / 2) ^ 2 = Real.cos theta := by
    rw [← Real.cos_two_mul']
    congr 1
    ring
  exact_mod_cast h

private theorem half_two_cos_sin (theta : ℝ) :
    2 * (Real.cos (theta / 2) : ℂ) * (Real.sin (theta / 2) : ℂ) =
      (Real.sin theta : ℂ) := by
  have h : 2 * Real.cos (theta / 2) * Real.sin (theta / 2) = Real.sin theta := by
    calc
      _ = 2 * Real.sin (theta / 2) * Real.cos (theta / 2) := by ring
      _ = Real.sin theta := by rw [← Real.sin_two_mul]; congr 1; ring
  exact_mod_cast h

theorem actual_spinLift_inverse (theta : ℝ) :
    spinLift (Real.cos (theta / 2)) (Real.sin (theta / 2)) *
      spinLift (Real.cos (theta / 2)) (-(Real.sin (theta / 2) : ℂ)) = 1 := by
  rw [spinLift_inverse_product]
  have h : (Real.cos (theta / 2) : ℂ) ^ 2 + (Real.sin (theta / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (theta / 2)
  rw [h, one_smul]

theorem actual_positive_normal_rotation (theta : ℝ) :
    spinLift (Real.cos (theta / 2)) (Real.sin (theta / 2)) * c3 *
        spinLift (Real.cos (theta / 2)) (-(Real.sin (theta / 2) : ℂ)) =
      (Real.cos theta : ℂ) • c3 + (Real.sin theta : ℂ) • c4 ∧
    spinLift (Real.cos (theta / 2)) (Real.sin (theta / 2)) * c4 *
        spinLift (Real.cos (theta / 2)) (-(Real.sin (theta / 2) : ℂ)) =
      -(Real.sin theta : ℂ) • c3 + (Real.cos theta : ℂ) • c4 := by
  constructor
  · rw [spinLift_c3_conjugation, half_cos_sub_sq, half_two_cos_sin]
  · rw [spinLift_c4_conjugation, half_cos_sub_sq, half_two_cos_sin]

/-- The spin-curvature convention is (1/2)*sum_{a<b} R_ijab*c_a*c_b. -/
def spinCurvature (r : Fin 6 → ℂ) : SpinMatrix := (1 / 2 : ℂ) • ∑ p, r p • bivector p
def plusCurvature (r : Fin 6 → ℂ) : PlusMatrix :=
  (1 / 2 : ℂ) • ∑ p, r p • spinPlus (bivector p)

theorem plusCurvature_restriction (r : Fin 6 → ℂ) :
    plusCurvature r = spinPlus (spinCurvature r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plusCurvature, spinCurvature, spinPlus, Fin.sum_univ_succ]

theorem trace_gamma_spinCurvature (h s : ℂ) (r : Fin 6 → ℂ) :
    Matrix.trace (gamma * spinLift h s * spinCurvature r) = 2 * s * r 0 := by
  simp only [spinCurvature, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum, trace_gamma_spinLift_bivector, smul_eq_mul]
  simp
  ring

theorem trace_plus_spinCurvature (h s : ℂ) (r : Fin 6 → ℂ) :
    Matrix.trace (spinPlus (spinLift h s) * plusCurvature r) = -s * (r 0 + r 5) := by
  simp only [plusCurvature, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum, trace_plus_spinLift_bivector, smul_eq_mul]
  simp [Fin.sum_univ_succ]
  ring

/-- The curvature part of -Epot in u1, after factorizing the actual tensor traces.
R indexes the six actual curvature pairs; f(p) denotes Tr(rho*F_E,p). -/
def u1SpinTrace (h s : ℂ) (R : Fin 6 → Fin 6 → ℂ) (a : ℂ) (f : Fin 6 → ℂ) : ℂ :=
  -∑ p, Matrix.trace (gamma * spinLift h s * bivector p) *
    (Matrix.trace (spinPlus (spinLift h s) * plusCurvature (R p)) * a +
      Matrix.trace (spinPlus (spinLift h s)) * f p)

theorem u1SpinTrace_eq (h s : ℂ) (R : Fin 6 → Fin 6 → ℂ) (a : ℂ) (f : Fin 6 → ℂ) :
    u1SpinTrace h s R a f =
      4 * s ^ 2 * (R 0 0 + R 0 5) * a - 8 * s * h * f 0 := by
  simp only [u1SpinTrace, trace_gamma_spinLift_bivector, trace_plus_spinCurvature,
    trace_plus_spinLift]
  simp
  ring

/-- The left-spin part of normal curvature survives; the arbitrary other tensor part vanishes. -/
def u0NormalCurvatureTrace (h s : ℂ) (r : Fin 6 → ℂ) (a b : ℂ) : ℂ :=
  Matrix.trace (gamma * spinLift h s * spinCurvature r) *
    Matrix.trace (spinPlus (spinLift h s)) * a + Matrix.trace (gamma * spinLift h s) * b

theorem u0NormalCurvatureTrace_eq (h s : ℂ) (r : Fin 6 → ℂ) (a b : ℂ) :
    u0NormalCurvatureTrace h s r a b = 4 * s * h * r 0 * a := by
  rw [u0NormalCurvatureTrace, trace_gamma_spinCurvature, trace_plus_spinLift,
    trace_gamma_spinLift]
  ring

/-- The oriented wedge pairing on pairs 12,13,14,23,24,34. -/
def wedgePair : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0]

/-- Tr(Gamma*c_i*c_j*c_k*c_l)=4*epsilon_ijkl for all ordered bivector pairs. -/
theorem trace_gamma_bivector_product (p q : Fin 6) :
    Matrix.trace (gamma * bivector p * bivector q) = 4 * wedgePair p q := by
  fin_cases p <;> fin_cases q <;>
    norm_num [gamma_diagonal, bivector_matrices, wedgePair, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- The S+ factor has complex dimension two, supplying the single extra factor two in I1. -/
theorem trace_gamma_bivector_with_plus_rank (p q : Fin 6) :
    Matrix.trace (gamma * bivector p * bivector q) * Matrix.trace (1 : PlusMatrix) =
      8 * wedgePair p q := by
  rw [trace_gamma_bivector_product]
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Fin.sum_univ_succ]
  ring

/-- The N1 sign after the stated normal Gaussian factor 1/(16*pi*sin(theta/2)^2).
This proves the finite normalization, not the Gaussian integral or heat asymptotic. -/
theorem u1_N1_normalization (theta : ℝ) (hs : Real.sin (theta / 2) ≠ 0)
    (R : Fin 6 → Fin 6 → ℂ) (a : ℂ) (f : Fin 6 → ℂ) :
    u1SpinTrace (Real.cos (theta / 2)) (Real.sin (theta / 2)) R a f /
        (16 * (Real.pi : ℂ) * (Real.sin (theta / 2) : ℂ) ^ 2) =
      -(1 / 2 : ℂ) * (-(R 0 0) / (2 * (Real.pi : ℂ)) +
        -(R 0 5) / (2 * (Real.pi : ℂ))) * a +
      Complex.I * (Real.cot (theta / 2) : ℂ) *
        (Complex.I * f 0 / (2 * (Real.pi : ℂ))) := by
  have hsC : (Real.sin (theta / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [u1SpinTrace_eq, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  field_simp [hsC, hpiC]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

/-- The triangular u0 transport factor has the positive sin(theta)/2 sign. -/
theorem u0_N2_normalization (theta : ℝ) (hs : Real.sin (theta / 2) ≠ 0)
    (r : Fin 6 → ℂ) (a b : ℂ) :
    (((Real.sin theta : ℂ) / 2) *
        u0NormalCurvatureTrace (Real.cos (theta / 2)) (Real.sin (theta / 2)) r a b) /
        (16 * (Real.pi : ℂ) * (Real.sin (theta / 2) : ℂ) ^ 4) =
      -(-(r 0) / (2 * (Real.pi : ℂ))) / 2 * (Real.cot (theta / 2) : ℂ) ^ 2 * a := by
  have hsC : (Real.sin (theta / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [u0NormalCurvatureTrace_eq, ← half_two_cos_sin, Real.cot_eq_cos_div_sin,
    Complex.ofReal_div]
  field_simp [hsC, hpiC]
  ring

/-- Pair symmetry is displayed explicitly when R3412 is replaced by the original R1234. -/
theorem u0_N2_of_pair_symmetry (theta : ℝ) (hs : Real.sin (theta / 2) ≠ 0)
    (R : Fin 6 → Fin 6 → ℂ) (hR : R 5 0 = R 0 5) (a b : ℂ) :
    (((Real.sin theta : ℂ) / 2) *
        u0NormalCurvatureTrace (Real.cos (theta / 2)) (Real.sin (theta / 2)) (R 5) a b) /
        (16 * (Real.pi : ℂ) * (Real.sin (theta / 2) : ℂ) ^ 4) =
      -(-(R 0 5) / (2 * (Real.pi : ℂ))) / 2 * (Real.cot (theta / 2) : ℂ) ^ 2 * a := by
  rw [u0_N2_normalization theta hs, hR]

theorem one_add_cot_sq (theta : ℝ) (hs : Real.sin (theta / 2) ≠ 0) :
    1 + Real.cot (theta / 2) ^ 2 = 1 / Real.sin (theta / 2) ^ 2 := by
  rw [Real.cot_eq_cos_div_sin]
  field_simp [hs]
  nlinarith [Real.sin_sq_add_cos_sq (theta / 2)]

/-- N1 plus N2, retaining the u0 correction, is exactly N3. -/
theorem N1_add_N2 (theta : ℝ) (hs : Real.sin (theta / 2) ≠ 0) (x y a b : ℂ) :
    (-(1 / 2 : ℂ) * (x + y) * a + Complex.I * (Real.cot (theta / 2) : ℂ) * b) +
        (-y / 2 * (Real.cot (theta / 2) : ℂ) ^ 2 * a) =
      -(1 / 2 : ℂ) * (x + y / (Real.sin (theta / 2) : ℂ) ^ 2) * a +
        Complex.I * (Real.cot (theta / 2) : ℂ) * b := by
  have h : 1 + (Real.cot (theta / 2) : ℂ) ^ 2 =
      1 / (Real.sin (theta / 2) : ℂ) ^ 2 := by exact_mod_cast one_add_cot_sq theta hs
  have h' : (Real.cot (theta / 2) : ℂ) ^ 2 = 1 / (Real.sin (theta / 2) : ℂ) ^ 2 - 1 := by
    calc
      _ = (1 + (Real.cot (theta / 2) : ℂ) ^ 2) - 1 := by ring
      _ = _ := by rw [h]
  rw [h']
  ring

/-- Substitution of the lower-root virtual traces a=2(cos(q theta)-1),
b=4*i*sin(q theta)*c gives exactly the already verified real N4 expression. -/
theorem N3_root_character_eq_sectorDensity (q : ℕ) (theta x y c : ℝ) :
    -(1 / 2 : ℂ) * ((x : ℂ) + (y : ℂ) / (Real.sin (theta / 2) : ℂ) ^ 2) *
        (2 * ((Real.cos ((q : ℝ) * theta) : ℂ) - 1)) +
      Complex.I * (Real.cot (theta / 2) : ℂ) *
        (4 * Complex.I * (Real.sin ((q : ℝ) * theta) : ℂ) * (c : ℂ)) =
      (sectorDensity q theta x y c : ℂ) := by
  unfold sectorDensity
  push_cast
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

abbrev RootMatrix := Matrix (Fin 3) (Fin 3) ℂ

/-- Complexification of one scalar line and the two specified root lines; rank stays three. -/
def rootDeck (q : ℕ) (theta : ℝ) : RootMatrix :=
  Matrix.diagonal ![1, rotation ((q : ℝ) * theta), (rotation ((q : ℝ) * theta))⁻¹]

/-- i*F/(2*pi) has the root entries 2*c and -2*c in the same ordered splitting. -/
def rootScaledCurvature (c : ℂ) : RootMatrix := Matrix.diagonal ![0, 2 * c, -2 * c]

def virtualCharacter (q : ℕ) (theta : ℝ) : ℂ := Matrix.trace (rootDeck q theta) - 3
def virtualCurvatureCharacter (q : ℕ) (theta : ℝ) (c : ℂ) : ℂ :=
  Matrix.trace (rootDeck q theta * rootScaledCurvature c)

theorem virtualCharacter_eq (q : ℕ) (theta : ℝ) :
    virtualCharacter q theta = 2 * ((Real.cos ((q : ℝ) * theta) : ℂ) - 1) := by
  unfold virtualCharacter rootDeck
  rw [Matrix.trace_diagonal]
  norm_num [Fin.sum_univ_succ]
  calc
    _ = rotation ((q : ℝ) * theta) + (rotation ((q : ℝ) * theta))⁻¹ - 2 := by ring
    _ = _ := by rw [rotation_add_inv]; push_cast; ring

theorem virtualCurvatureCharacter_eq (q : ℕ) (theta : ℝ) (c : ℂ) :
    virtualCurvatureCharacter q theta c = 4 * Complex.I *
      (Real.sin ((q : ℝ) * theta) : ℂ) * c := by
  norm_num [virtualCurvatureCharacter, rootDeck, rootScaledCurvature, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  calc
    _ = 2 * c * (rotation ((q : ℝ) * theta) - (rotation ((q : ℝ) * theta))⁻¹) := by ring
    _ = _ := by rw [rotation_sub_inv]; push_cast; ring

/-- With the actual three line matrix formulas, N3 is the same N4 density used by Fourier. -/
theorem N3_virtual_character_eq_sectorDensity (q : ℕ) (theta x y c : ℝ) :
    -(1 / 2 : ℂ) * ((x : ℂ) + (y : ℂ) / (Real.sin (theta / 2) : ℂ) ^ 2) *
        virtualCharacter q theta +
      Complex.I * (Real.cot (theta / 2) : ℂ) * virtualCurvatureCharacter q theta c =
      (sectorDensity q theta x y c : ℂ) := by
  rw [virtualCharacter_eq, virtualCurvatureCharacter_eq]
  exact N3_root_character_eq_sectorDensity q theta x y c

#print axioms clifford_relations
#print axioms actual_positive_normal_rotation
#print axioms trace_gamma_spinLift_bivector
#print axioms trace_plus_spinLift_bivector
#print axioms u1SpinTrace_eq
#print axioms u0NormalCurvatureTrace_eq
#print axioms trace_gamma_bivector_product
#print axioms u1_N1_normalization
#print axioms u0_N2_of_pair_symmetry
#print axioms N1_add_N2
#print axioms N3_root_character_eq_sectorDensity
#print axioms virtualCharacter_eq
#print axioms virtualCurvatureCharacter_eq
#print axioms N3_virtual_character_eq_sectorDensity

end KnotHolonomy.ContractRevision20261109.SourceCliffordTrace

end
