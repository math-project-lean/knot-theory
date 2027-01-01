import KnotHolonomy.ContractRevision20261020.NativeFixedChartHodge

set_option maxHeartbeats 8000000

/-!
SOURCE ONLY. Finite algebra for the SAME original ordered pairs
01,02,03,23,31,12. The matrices below are coefficient calculations, not new
geometric Hodge operators or replacement tensor spaces.

The infinitesimal inverse-metric variation is combined with the trace term
of the actual signed-density derivative. No metric positivity, orientation,
smoothness, parallelness, Sobolev admission, or analytic conclusion is assumed
by this finite identity. Its actual geometric substitution is a separate file.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientAlgebra
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

/-- The original inverse-Gram two-by-two minor in its original pair order. -/
def hodgeMinorMatrix (H : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun k l =>
    H (ASDGeometry.pairFirst l) (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
      H (ASDGeometry.pairSecond l) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) -
    H (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
      H (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))

/-- The literal first variation of this quadratic minor. -/
def hodgeMinorVariation (H D : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ := fun k l =>
  D (ASDGeometry.pairFirst l) (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
      H (ASDGeometry.pairSecond l) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) +
  H (ASDGeometry.pairFirst l) (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
      D (ASDGeometry.pairSecond l) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) -
  D (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
      H (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) -
  H (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
      D (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))

/-- The two covariant-slot correction matrix. Entry C r s sends the s-th
actual frame vector to the r-th. This convention will be instantiated by
C r s = christoffel g a z r direction s. -/
def pairConnectionMatrix (C : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ := fun k l =>
  (if ASDGeometry.pairSecond k = ASDGeometry.pairSecond l then
    C (ASDGeometry.pairFirst l) (ASDGeometry.pairFirst k) else 0) -
  (if ASDGeometry.pairSecond k = ASDGeometry.pairFirst l then
    C (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst k) else 0) +
  (if ASDGeometry.pairFirst k = ASDGeometry.pairFirst l then
    C (ASDGeometry.pairSecond l) (ASDGeometry.pairSecond k) else 0) -
  (if ASDGeometry.pairFirst k = ASDGeometry.pairSecond l then
    C (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond k) else 0)

/-- The trace-density term and inverse-Gram derivative are precisely the
commutator with the SAME two-slot connection matrix. This is a finite identity
for arbitrary H,C; no conclusion about an actual connection is an input. -/
theorem hodgeMinorVariation_connection
    (H C : Matrix (Fin 4) (Fin 4) ℝ) (k l : Fin 6) :
    Matrix.trace C * hodgeMinorMatrix H k l +
        hodgeMinorVariation H (-(C * H + H * Cᵀ)) k l =
      (∑ s : Fin 6, pairConnectionMatrix C k s * hodgeMinorMatrix H s l) -
        ∑ s : Fin 6, hodgeMinorMatrix H k s * pairConnectionMatrix C s l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [hodgeMinorMatrix, hodgeMinorVariation, pairConnectionMatrix,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.add_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> ring

section ActualAlternatingValues
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The finite matrix is the literal correction of the two actual arguments
of an alternating tensor. The frame need not be selected or measurable. -/
theorem pairConnectionMatrix_apply_actual
    (C : Matrix (Fin 4) (Fin 4) ℝ) (A : V [⋀^Fin 2]→L[ℝ] W)
    (v : Fin 4 → V) (k : Fin 6) :
    (∑ l : Fin 6, pairConnectionMatrix C k l •
      A ![v (ASDGeometry.pairFirst l), v (ASDGeometry.pairSecond l)]) =
    (∑ i : Fin 4, C i (ASDGeometry.pairFirst k) •
      A ![v i, v (ASDGeometry.pairSecond k)]) +
    ∑ i : Fin 4, C i (ASDGeometry.pairSecond k) •
      A ![v (ASDGeometry.pairFirst k), v i] := by
  have h10 := actualTwoForm_swap A (v 1) (v 0)
  have h20 := actualTwoForm_swap A (v 2) (v 0)
  have h30 := actualTwoForm_swap A (v 3) (v 0)
  have h32 := actualTwoForm_swap A (v 3) (v 2)
  have h13 := actualTwoForm_swap A (v 1) (v 3)
  have h21 := actualTwoForm_swap A (v 2) (v 1)
  fin_cases k <;>
    simp [pairConnectionMatrix, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
      Fin.sum_univ_succ, actualTwoForm_same, h10, h20, h30, h32, h13, h21] <;> module
end ActualAlternatingValues

#print axioms hodgeMinorVariation_connection
#print axioms pairConnectionMatrix_apply_actual
end KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientAlgebra
