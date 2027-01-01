import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01LocalOrientationTransition
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Orientation calibration is computed from the ACTUAL Jacobian, not
installed as a positive input. Zero is excluded only by the separately proved
invertibility of the actual chart whose determinant is supplied. -/
def jacobianCalibration (a : ℝ) : ℝ := if 0 < a then 1 else -1

theorem jacobianCalibration_sq (a : ℝ) : jacobianCalibration a ^ 2 = 1 := by
  unfold jacobianCalibration
  split <;> norm_num

theorem jacobianCalibration_mul_pos (a : ℝ) (ha : a ≠ 0) :
    0 < jacobianCalibration a * a := by
  unfold jacobianCalibration
  split
  · simpa using ‹0 < a›
  · have h : a < 0 := lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < a›) ha
    simpa using neg_pos.mpr h

/-- Calibrating both actual chart signs makes the genuine Jacobian cocycle
positive. The relation t*a=b is proved by the actual chain rule upstream. -/
theorem calibrated_transition_positive (a b t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : t * a = b) :
    0 < jacobianCalibration b * t * jacobianCalibration a := by
  have hden := jacobianCalibration_mul_pos a ha
  have hnum := jacobianCalibration_mul_pos b hb
  have he : (jacobianCalibration b * t * jacobianCalibration a) *
      (jacobianCalibration a * a) = jacobianCalibration b * b := by
    calc
      _ = jacobianCalibration b * (t * a) * jacobianCalibration a ^ 2 := by ring
      _ = _ := by rw [h,jacobianCalibration_sq,mul_one]
  have hp : 0 < (jacobianCalibration b * t * jacobianCalibration a) *
      (jacobianCalibration a * a) := he.symm ▸ hnum
  by_contra hn
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hden.le) hp

#print axioms jacobianCalibration_sq
#print axioms jacobianCalibration_mul_pos
#print axioms calibrated_transition_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
