import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open ContinuousAlternatingMap
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry

def filledFrame (j : Fin 4) : E4 := EuclideanSpace.single j (1 : ℝ)
def boundaryFrame (j : Fin 3) : E4 := filledFrame j.succ
def outwardFrame : Fin 4 → E4 := Fin.cons (-filledFrame 0) boundaryFrame

/-- The outward-first frame of the native nonnegative normal chart is the
original coordinate frame with its inward normal negated. -/
theorem outwardFrame_eq_update :
    outwardFrame = Function.update filledFrame 0 (-filledFrame 0) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [outwardFrame]
  | succ j => simp [outwardFrame,boundaryFrame,Fin.succ_ne_zero]

theorem outwardFirst_coefficient (a : E4 [⋀^Fin 4]→L[ℝ] ℂ) :
    a outwardFrame = -a filledFrame := by
  rw [outwardFrame_eq_update, ← neg_one_smul ℝ (filledFrame 0), a.map_update_smul,
    Function.update_eq_self, neg_one_smul]

/-- The missing-normal summand in the actual native exterior derivative
is exactly the inward derivative of the tangential coefficient. -/
theorem derivative_normal_plus_tangential
    (L : E4 →L[ℝ] E4 [⋀^Fin 3]→L[ℝ] ℂ) :
    (alternatizeUncurryFin L) filledFrame =
      L (filledFrame 0) boundaryFrame +
        ∑ j : Fin 3, (-1 : ℤ) ^ j.succ.val • L (filledFrame j.succ) (j.succ.removeNth filledFrame) := by
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have he : (0 : Fin 4).removeNth filledFrame = boundaryFrame := by
    funext j
    rfl
  simp only [he,Fin.val_zero,pow_zero,one_zsmul]

#print axioms outwardFirst_coefficient
#print axioms derivative_normal_plus_tangential
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
