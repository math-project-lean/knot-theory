import P040DG11SignedSum
import P040DG06NormalBoxHomotopy
import P040DG03NormalPointDerivative
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open Set Function Filter CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry

/-- Divide a genuine normal derivative by the same positive radius used
in the actual DG03 normal box. -/
def positiveRadiusDerivative (r : ℝ) (hr : 0<r) (L : E4 ≃L[ℝ] E4) : E4 ≃L[ℝ] E4 :=
  L.trans (ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=E4)
    (Units.mk0 (r⁻¹) (inv_ne_zero hr.ne')))

lemma positiveRadiusDerivative_coe (r : ℝ) (hr : 0<r) (L : E4 ≃L[ℝ] E4) :
    (positiveRadiusDerivative r hr L).toContinuousLinearMap = r⁻¹ • L.toContinuousLinearMap := by
  ext v
  rfl

lemma positiveRadiusDerivative_det (r : ℝ) (hr : 0<r) (L : E4 ≃L[ℝ] E4) :
    LinearMap.det (positiveRadiusDerivative r hr L).toLinearMap =
      r⁻¹ ^ 4 * LinearMap.det L.toLinearMap := by
  change (positiveRadiusDerivative r hr L).toContinuousLinearMap.det = _
  rw [positiveRadiusDerivative_coe]
  change LinearMap.det (r⁻¹ • L.toLinearMap) = _
  rw [LinearMap.det_smul]
  simp

/-- Positive radius normalization introduces no local sign change. -/
theorem positiveRadiusDerivative_sign (r : ℝ) (hr : 0<r) (L : E4 ≃L[ℝ] E4) :
    SignType.sign (LinearMap.det (positiveRadiusDerivative r hr L).toLinearMap) =
      SignType.sign (LinearMap.det L.toLinearMap) := by
  rw [positiveRadiusDerivative_det,sign_mul,sign_pos (pow_pos (inv_pos.mpr hr) 4),one_mul]

lemma positiveRadiusDerivative_hasFDerivAt (r : ℝ) (hr : 0<r) (L : E4 ≃L[ℝ] E4)
    (f : E4 → E4) (hf : HasFDerivAt f L.toContinuousLinearMap 0) :
    HasFDerivAt (fun v => r⁻¹ • f v) (positiveRadiusDerivative r hr L).toContinuousLinearMap 0 := by
  rw [positiveRadiusDerivative_coe]
  exact hf.const_smul r⁻¹

#print axioms positiveRadiusDerivative_sign
#print axioms positiveRadiusDerivative_hasFDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
