import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import Mathlib.Tactic.Module

noncomputable section
open KnotHolonomy.FullContracts20261013
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open private wedgeCoeff unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The literal finite Hodge row in the original orthonormal-frame formula.
The orientation sign is kept separate, so it can later be the original sign. -/
def hodgeRow (F : Fin 4 → Fin 4 → V) (i j : Fin 4) : V :=
  ∑ k : Fin 6, wedgeCoeff (unitVec i) (unitVec j) k •
    F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))

def antisymmetricRow (T : Fin 4 → Fin 4 → V) (i j : Fin 4) : V :=
  T i j - T j i

/-- The connection action in the two final covariant tensor slots. -/
def twoSlotAction (w : Fin 4 → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → V)
    (i j : Fin 4) : V :=
  (∑ k : Fin 4, w i k • T k j) + ∑ k : Fin 4, w j k • T i k

theorem antisymmetricRow_twoSlotAction
    (w : Fin 4 → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → V) :
    antisymmetricRow (twoSlotAction w T) = twoSlotAction w (antisymmetricRow T) := by
  funext i j
  simp only [antisymmetricRow, twoSlotAction, smul_sub, Finset.sum_sub_distrib]
  abel

/-- The original six complementary-pair coefficients commute with a skew
connection matrix on an actual alternating two-row. This is the finite
algebraic part of parallel Hodge; no differential conclusion is assumed. -/
theorem hodgeRow_commutes_with_skew_twoSlotAction
    (w : Fin 4 → Fin 4 → ℝ) (hw : ∀ i j, w i j = -w j i)
    (T : Fin 4 → Fin 4 → V) :
    hodgeRow (twoSlotAction w (antisymmetricRow T)) =
      twoSlotAction w (hodgeRow (antisymmetricRow T)) := by
  have hd (i : Fin 4) : w i i = 0 := by
    have h := hw i i
    linarith
  have h10 := hw 1 0
  have h20 := hw 2 0
  have h30 := hw 3 0
  have h21 := hw 2 1
  have h31 := hw 3 1
  have h32 := hw 3 2
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeRow, twoSlotAction, antisymmetricRow, Fin.sum_univ_succ,
      wedgeCoeff, unitVec, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
      ASDGeometry.complementaryPair, hd, h10, h20, h30, h21, h31, h32] <;>
    module

theorem signed_hodgeRow_commutes_with_skew_twoSlotAction
    (s : ℝ) (w : Fin 4 → Fin 4 → ℝ) (hw : ∀ i j, w i j = -w j i)
    (T : Fin 4 → Fin 4 → V) :
    (fun i j => s • hodgeRow (twoSlotAction w (antisymmetricRow T)) i j) =
      twoSlotAction w (fun i j => s • hodgeRow (antisymmetricRow T) i j) := by
  rw [hodgeRow_commutes_with_skew_twoSlotAction w hw T]
  funext i j
  simp only [twoSlotAction, smul_add, Finset.smul_sum, smul_comm s]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAlgebra
