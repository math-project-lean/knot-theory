import KnotHolonomy.ContractRevision20261109.SourceASDSymbol

/-!
Finite connection intertwiners for the same specified ASD/Clifford basis.

The natural matrix spaces are Hom(S+,S-) and End(S+). Their second tensor
factor is the dual of S+. The invariant J2 identification is proved below,
including the actual normal spin lift and the actual plus-curvature traces.
The six independent LC coefficients act on the same covector and alternating
two-form coordinates. Both source and self-dual target actions are linked to
the diagonal blocks of the original full spin matrices.

These are finite identities, not a bundled smooth-connection, SO(4) descent,
domain, heat-kernel or index theorem. The ordinary same-reference connection
argument is in NATIVE_ASD_SPIN_CONNECTION_SUPPLEMENT_KO.txt. No new global
Input, primitive-character restriction, axiom or admitted proof is introduced.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open scoped BigOperators Matrix
open Finset

namespace KnotHolonomy.ContractRevision20261109.SourceSpinConnection

open SourceCliffordTrace SourceASDSymbol

theorem J2_square : J2 * J2 = -(1 : PlusMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem J2_inverse_pair : J2 * (-J2) = (1 : PlusMatrix) ∧
    (-J2) * J2 = (1 : PlusMatrix) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [J2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- The dual infinitesimal action, in the dual column basis. -/
def dualLie (B : PlusMatrix) : PlusMatrix := -B.transpose

private theorem lower_diagonal_of_trace_zero (B : PlusMatrix) (hB : Matrix.trace B = 0) :
    B 1 1 = -B 0 0 := by
  have h : B 0 0 + B 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ] using hB
  calc
    B 1 1 = (B 0 0 + B 1 1) - B 0 0 := by ring
    _ = -B 0 0 := by rw [h]; ring

theorem dualLie_eq_J2_conjugate (B : PlusMatrix) (hB : Matrix.trace B = 0) :
    dualLie B = J2 * B * (-J2) := by
  have h := lower_diagonal_of_trace_zero B hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualLie, J2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h]

theorem dualLie_J2_intertwines (B : PlusMatrix) (hB : Matrix.trace B = 0) :
    dualLie B * J2 = J2 * B := by
  rw [dualLie_eq_J2_conjugate B hB, Matrix.mul_assoc, J2_inverse_pair.2, mul_one]

/-- In matrix coordinates M is in Hom, while M*J2 has a primal second factor. -/
theorem right_connection_J2_intertwines (B M : PlusMatrix) (hB : Matrix.trace B = 0) :
    (- (M * B)) * J2 = (M * J2) * B.transpose := by
  have h := lower_diagonal_of_trace_zero B hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_succ, h] <;> ring

/-- This formula is the actual two-by-two adjugate; invertibility is not assumed. -/
def adjugateTwo (g : PlusMatrix) : PlusMatrix :=
  !![g 1 1, -g 0 1; -g 1 0, g 0 0]

def determinantTwo (g : PlusMatrix) : ℂ := g 0 0 * g 1 1 - g 0 1 * g 1 0

theorem adjugateTwo_products (g : PlusMatrix) :
    g * adjugateTwo g = determinantTwo g • (1 : PlusMatrix) ∧
      adjugateTwo g * g = determinantTwo g • (1 : PlusMatrix) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [adjugateTwo, determinantTwo, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- For determinant one this is precisely g^(-T)=J2*g*J2^(-1). -/
theorem dual_adjugate_eq_J2_conjugate (g : PlusMatrix) :
    (adjugateTwo g).transpose = J2 * g * (-J2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugateTwo, J2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem plusCurvature_trace_zero (r : Fin 6 → ℂ) : Matrix.trace (plusCurvature r) = 0 := by
  simp [plusCurvature, spinPlus, bivector_matrices, Matrix.trace,
    Matrix.diag_apply, Fin.sum_univ_succ]
  ring

theorem actual_plusCurvature_dual (r : Fin 6 → ℂ) :
    dualLie (plusCurvature r) = J2 * plusCurvature r * (-J2) :=
  dualLie_eq_J2_conjugate _ (plusCurvature_trace_zero r)

theorem actual_plus_connection_J2 (r : Fin 6 → ℂ) (M : PlusMatrix) :
    (-(M * plusCurvature r)) * J2 = (M * J2) * (plusCurvature r).transpose :=
  right_connection_J2_intertwines _ _ (plusCurvature_trace_zero r)

theorem normal_plus_lift_adjugate (h s : ℂ) :
    adjugateTwo (spinPlus (spinLift h s)) = spinPlus (spinLift h (-s)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugateTwo, spinPlus, spinLift_matrix]

theorem normal_plus_lift_determinant (h s : ℂ) :
    determinantTwo (spinPlus (spinLift h s)) = h ^ 2 + s ^ 2 := by
  simp [determinantTwo, spinPlus, spinLift_matrix]
  ring_nf
  simp [Complex.I_sq]

/-- The actual trigonometric normal lift supplies determinant one without a new hypothesis. -/
theorem actual_normal_plus_lift_inverse (theta : ℝ) :
    let g := spinPlus (spinLift (Real.cos (theta / 2)) (Real.sin (theta / 2)))
    g * adjugateTwo g = 1 ∧ adjugateTwo g * g = 1 := by
  dsimp
  have h : determinantTwo
      (spinPlus (spinLift (Real.cos (theta / 2)) (Real.sin (theta / 2)))) = 1 := by
    rw [normal_plus_lift_determinant]
    exact_mod_cast Real.cos_sq_add_sin_sq (theta / 2)
  simpa only [h, one_smul] using adjugateTwo_products
    (spinPlus (spinLift (Real.cos (theta / 2)) (Real.sin (theta / 2))))

theorem J2_conjugate_trace (M : PlusMatrix) :
    Matrix.trace (J2 * M * (-J2)) = Matrix.trace M := by
  simp [J2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_succ]
  ring

/-- The dual twist has exactly the primal trace, not its sign reversal. -/
theorem dual_group_lie_trace (g B : PlusMatrix) (hB : Matrix.trace B = 0) :
    Matrix.trace ((adjugateTwo g).transpose * dualLie B) = Matrix.trace (g * B) := by
  rw [dual_adjugate_eq_J2_conjugate, dualLie_eq_J2_conjugate B hB]
  calc
    _ = Matrix.trace (J2 * (g * B) * (-J2)) := by
      congr 1
      calc
        _ = (J2 * g) * ((-J2) * J2) * B * (-J2) := by simp only [Matrix.mul_assoc]
        _ = J2 * (g * B) * (-J2) := by
          rw [J2_inverse_pair.2, mul_one]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (g * B) := J2_conjugate_trace _

theorem actual_dual_plus_curvature_trace (h s : ℂ) (r : Fin 6 → ℂ) :
    Matrix.trace ((spinPlus (spinLift h (-s))).transpose * dualLie (plusCurvature r)) =
      -s * (r 0 + r 5) := by
  rw [← normal_plus_lift_adjugate, dual_group_lie_trace _ _ (plusCurvature_trace_zero r)]
  exact trace_plus_spinCurvature h s r

theorem actual_dual_plus_lift_trace (h s : ℂ) :
    Matrix.trace ((spinPlus (spinLift h (-s))).transpose) = 2 * h := by
  rw [← normal_plus_lift_adjugate, dual_adjugate_eq_J2_conjugate, J2_conjugate_trace]
  exact trace_plus_spinLift h s

/-- The actual original native order is 01,02,03,23,31,12. -/
def nativePairCoordinates (w : TwoCoordinates) : TwoCoordinates :=
  ![w 0, w 1, w 2, w 5, -w 4, w 3]

def ascendingPairCoordinates (v : TwoCoordinates) : TwoCoordinates :=
  ![v 0, v 1, v 2, v 5, -v 4, v 3]

def nativeHodgeSwap (v : TwoCoordinates) : TwoCoordinates :=
  ![v 3, v 4, v 5, v 0, v 1, v 2]

theorem native_pair_coordinates_inverse (w : TwoCoordinates) :
    ascendingPairCoordinates (nativePairCoordinates w) = w ∧
      nativePairCoordinates (ascendingPairCoordinates w) = w := by
  constructor <;> funext p <;> fin_cases p <;>
    simp [ascendingPairCoordinates, nativePairCoordinates]

theorem native_pair_hodge_intertwines (w : TwoCoordinates) :
    nativePairCoordinates (hodgeStarTwo w) = nativeHodgeSwap (nativePairCoordinates w) := by
  funext p
  fin_cases p <;> simp [nativePairCoordinates, nativeHodgeSwap, hodgeStarTwo]

/-- omega_ij=<nabla e_i,e_j>, with the same ascending six-pair order. -/
def skewConnection (r : Fin 6 → ℂ) : SpinMatrix :=
  !![0, r 0, r 1, r 2; -r 0, 0, r 3, r 4;
     -r 1, -r 3, 0, r 5; -r 2, -r 4, -r 5, 0]

/-- The actual correction -sum_j omega_ij*a_j on a covector. -/
def covectorConnection (r : Fin 6 → ℂ) (a : OneCoordinates) : OneCoordinates :=
  fun i => -∑ j, skewConnection r i j * a j

def alternatingMatrix (w : TwoCoordinates) : SpinMatrix :=
  !![0, w 0, w 1, w 2; -w 0, 0, w 3, w 4;
     -w 1, -w 3, 0, w 5; -w 2, -w 4, -w 5, 0]

def alternatingReadout (M : SpinMatrix) : TwoCoordinates :=
  ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

/-- -omega_ik*w_kj-omega_jk*w_ik, with the antisymmetry signs kept. -/
def alternatingConnection (r : Fin 6 → ℂ) (w : TwoCoordinates) : TwoCoordinates :=
  alternatingReadout (alternatingMatrix w * skewConnection r - skewConnection r * alternatingMatrix w)

def minusConnection (r : Fin 6 → ℂ) : PlusMatrix :=
  let B := spinCurvature r
  !![B 0 0, B 0 1; B 1 0, B 1 1]

def targetConnection (r : Fin 6 → ℂ) (b : OneCoordinates) : OneCoordinates :=
  ![0, (r 1 - r 4) * b 3 - (r 2 + r 3) * b 2,
    (r 2 + r 3) * b 1 - (r 0 + r 5) * b 3,
    (r 0 + r 5) * b 2 - (r 1 - r 4) * b 1]

theorem alternating_connection_is_actual_slot_action (r : Fin 6 → ℂ)
    (w : TwoCoordinates) (i j : Fin 4) :
    alternatingMatrix (alternatingConnection r w) i j =
      -(∑ k, skewConnection r i k * alternatingMatrix w k j) -
        ∑ k, skewConnection r j k * alternatingMatrix w i k := by
  fin_cases i <;> fin_cases j <;>
    simp [alternatingMatrix, alternatingConnection, alternatingReadout, skewConnection,
      Fin.sum_univ_succ] <;> ring

theorem alternating_connection_preserves_selfDual (r : Fin 6 → ℂ) (b : OneCoordinates) :
    alternatingConnection r (selfDualEmbed ![b 1, b 2, b 3]) =
      selfDualEmbed ![targetConnection r b 1, targetConnection r b 2, targetConnection r b 3] := by
  funext p
  fin_cases p <;>
    simp [alternatingConnection, alternatingReadout, alternatingMatrix, skewConnection,
      selfDualEmbed, targetConnection] <;> ring

theorem source_frame_connection_intertwines (r : Fin 6 → ℂ) (a : OneCoordinates) :
    minusConnection r * sourceFrame a - sourceFrame a * plusCurvature r =
      sourceFrame (covectorConnection r a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minusConnection, spinCurvature, plusCurvature, spinPlus, bivector_matrices,
      sourceFrame, J1, J2, J3, covectorConnection, skewConnection,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg] <;> ring

theorem target_frame_connection_intertwines (r : Fin 6 → ℂ) (b : OneCoordinates) :
    plusCurvature r * targetFrame b - targetFrame b * plusCurvature r =
      targetFrame (targetConnection r b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plusCurvature, spinPlus, bivector_matrices, targetFrame, J1, J2, J3,
      targetConnection, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

/-- Both natural matrix actions kill the central pair (-I,-I). -/
theorem central_pair_action_trivial (M : PlusMatrix) :
    (-(1 : PlusMatrix)) * M * (-(1 : PlusMatrix)) = M := by simp

end KnotHolonomy.ContractRevision20261109.SourceSpinConnection
