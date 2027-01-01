import Actual983Calibration
noncomputable section
set_option autoImplicit false
open Function Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native950_frame_conjugate_det (e:E≃L[ℝ]F) (P:E→E) (x:E)
 (hp:DifferentiableAt ℝ P x) :
 (fderiv ℝ (fun v=>e (P (e.symm v))) (e x)).det=(fderiv ℝ P x).det :=by
 have hp0:HasFDerivAt P (fderiv ℝ P x) (e.symm (e x)):=by
  rw [e.symm_apply_apply]
  exact hp.hasFDerivAt
 have h:HasFDerivAt (fun v=>e (P (e.symm v)))
  (e.toContinuousLinearMap.comp ((fderiv ℝ P x).comp e.symm.toContinuousLinearMap)) (e x):=
  e.hasFDerivAt.comp (e x) (hp0.comp (e x) e.symm.hasFDerivAt)
 rw [h.fderiv]
 exact LinearMap.det_conj (fderiv ℝ P x).toLinearMap e.toLinearEquiv

/-- Coordinate changes use the actual inverse frame on the source. -/
def native950FrameConjugate (e:E≃L[ℝ]F) (P:OpenPartialHomeomorph E E) :
 OpenPartialHomeomorph F F:=
 e.symm.toHomeomorph.toOpenPartialHomeomorph.trans
  (P.trans e.toHomeomorph.toOpenPartialHomeomorph)

theorem native950_frame_source (e:E≃L[ℝ]F) (P:OpenPartialHomeomorph E E) (x:F) :
 x∈(native950FrameConjugate e P).source ↔ e.symm x∈P.source :=by
 simp [native950FrameConjugate]

theorem native950_frame_apply (e:E≃L[ℝ]F) (P:OpenPartialHomeomorph E E) (x:E) :
 native950FrameConjugate e P (e x)=e (P x) :=by
 change e (P (e.symm (e x)))=e (P x)
 rw [e.symm_apply_apply]
#print axioms native950_frame_conjugate_det
#print axioms native950_frame_source
#print axioms native950_frame_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
