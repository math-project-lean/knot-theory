import P046FiniteSymbol
import P046TransposeE27

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory
open scoped Topology
open P038.SignedFourier

namespace P046.SymbolOperator.FiniteSymbol

theorem normBound_nonneg {d r t : ℕ} {s : ℤ} (a : FiniteSymbol d r t s) :
    0 ≤ a.normBound := by
  unfold normBound
  exact mul_nonneg (mul_nonneg (inverseBound_nonneg _)
    (integral_nonneg fun ζ => kernelMajorant_nonneg d s a.fourierBound a.fourierBound_nonneg ζ))
    (forwardBound_nonneg _)

/-- This is exactly E22 evaluated at -s-1; only its integer output index is
normalized from (-s-1)+1 to -s. -/
def orderCast (d r : ℕ) (s t : ℤ) (h : s = t) :
    Chart d r s ≃ₗᵢ[ℝ] Chart d r t := by
  subst t
  exact LinearIsometryEquiv.refl ℝ _

def dualOrderOperator {d r t : ℕ} (s : ℤ) (a : FiniteSymbol d r t (-s-1)) :
    Chart d r (-s-1) →L[ℝ] Chart d t (-s) :=
  (orderCast d t ((-s-1)+1) (-s) (by omega)).toContinuousLinearEquiv.toContinuousLinearMap.comp a.operator

theorem dualOrderOperator_bound {d r t : ℕ} (s : ℤ)
    (a : FiniteSymbol d r t (-s-1)) (u : Chart d r (-s-1)) :
    ‖a.dualOrderOperator s u‖ ≤ a.normBound * ‖u‖ := by
  change ‖orderCast d t ((-s-1)+1) (-s) (by omega) (a.operator u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact a.operator_bound u

theorem dualOrderOperator_opNorm {d r t : ℕ} (s : ℤ)
    (a : FiniteSymbol d r t (-s-1)) : ‖a.dualOrderOperator s‖ ≤ a.normBound := by
  exact ContinuousLinearMap.opNorm_le_bound _ a.normBound_nonneg (a.dualOrderOperator_bound s)

/-- E24 consumes the proved E22 map of this very finite symbol. -/
def realTranspose {d r t : ℕ} (s : ℤ) (a : FiniteSymbol d r t (-s-1)) :
    Chart d t s →L[ℝ] Chart d r (s+1) :=
  P046.Transpose.transpose d r t s (a.dualOrderOperator s)

theorem realTranspose_original_test {d r t : ℕ} (s : ℤ)
    (a : FiniteSymbol d r t (-s-1)) (u : Chart d t s) (f : P046.SignedTests.Test d r) :
    P046.SignedTests.distribution d r (s+1) (a.realTranspose s u) f =
      P046.Transpose.realPair d t s (-s) u
        (a.dualOrderOperator s (P046.SignedTests.insertion d r (-s-1) f)) :=
  P046.E27Input.transpose_original_distribution d r t s (a.dualOrderOperator s) u f

theorem realTranspose_bound {d r t : ℕ} (s : ℤ)
    (a : FiniteSymbol d r t (-s-1)) (u : Chart d t s) :
    ‖a.realTranspose s u‖ ≤
      (inverseBound (s+1) * forwardBound (-s) * a.normBound *
        inverseBound (-s-1) * forwardBound s) * ‖u‖ := by
  apply (P046.Transpose.transpose_norm_bound d r t s (a.dualOrderOperator s) u).trans
  have hi := inverseBound_nonneg (s+1)
  have hf := forwardBound_nonneg (-s)
  have hi' := inverseBound_nonneg (-s-1)
  have hf' := forwardBound_nonneg s
  gcongr
  exact a.dualOrderOperator_opNorm s

end P046.SymbolOperator.FiniteSymbol

namespace P046.E27Input
open P046.SymbolOperator

/-- The E27 regularizing expression constructed from the actual E22 q/b
operators, preserving their finite-symbol values and the -s-1 index. -/
def finiteSymbolTerm {d r t : ℕ} (s : ℤ)
    (q : FiniteSymbol d r t (-s-1)) (b : FiniteSymbol d r r (-s-1))
    (f : Chart d t s) (w : Chart d r s) : Chart d r (s+1) :=
  regularizingTerm d r t s (q.dualOrderOperator s) (b.dualOrderOperator s) f w

theorem finiteSymbolTerm_original_test {d r t : ℕ} (s : ℤ)
    (q : FiniteSymbol d r t (-s-1)) (b : FiniteSymbol d r r (-s-1))
    (f : Chart d t s) (w : Chart d r s) (g : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (finiteSymbolTerm s q b f w) g =
      Transpose.realPair d t s (-s) f
        (q.dualOrderOperator s (SignedTests.insertion d r (-s-1) g)) -
      Transpose.realPair d r s (-s) w
        (b.dualOrderOperator s (SignedTests.insertion d r (-s-1) g)) :=
  regularizingTerm_real_test d r t s (q.dualOrderOperator s) (b.dualOrderOperator s) f w g

theorem finiteSymbolTerm_bound {d r t : ℕ} (s : ℤ)
    (q : FiniteSymbol d r t (-s-1)) (b : FiniteSymbol d r r (-s-1))
    (f : Chart d t s) (w : Chart d r s) :
    ‖finiteSymbolTerm s q b f w‖ ≤
      (inverseBound (s+1) * forwardBound (-s) * q.normBound *
        inverseBound (-s-1) * forwardBound s) * ‖f‖ +
      (inverseBound (s+1) * forwardBound (-s) * b.normBound *
        inverseBound (-s-1) * forwardBound s) * ‖w‖ := by
  exact (norm_sub_le _ _).trans (add_le_add
    (q.realTranspose_bound s f) (b.realTranspose_bound s w))

end P046.E27Input
