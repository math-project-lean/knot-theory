import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover
import Mathlib.LinearAlgebra.Determinant

/-!
The SIGNED Jacobian of the original radius-preserving angle cover.
The argument uses the actual positive radial/angular frame and the same
Fréchet derivative. No smoothness of the projection at the branch axis
and no complex-power replacement is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology
open scoped ContDiff Matrix
namespace KnotHolonomy.ContractRevision20261109.SourceNativeCoverOrientation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

def normalFrameDet (u v : E2) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![u,v]

theorem normalFrameDet_eq (u v : E2) :
    normalFrameDet u v=sourceFrameDet u v := by
  simp [normalFrameDet,sourceFrameDet,Module.Basis.det_apply,Matrix.det_fin_two,
    Module.Basis.toMatrix_apply]

theorem normalFrameDet_map (L : E2 →L[ℝ] E2) (u v : E2) :
    normalFrameDet (L u) (L v)=L.det*normalFrameDet u v := by
  have he : (![L u,L v] : Fin 2→E2)=L∘![u,v] := by
    funext i
    fin_cases i <;> rfl
  rw [normalFrameDet,he]
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det_comp L.toLinearMap ![u,v]

theorem nativePolarFrame_det (θ : ℝ) :
    normalFrameDet (circlePoint (Circle.exp θ))
      (quarterTurn (circlePoint (Circle.exp θ)))=1 := by
  rw [normalFrameDet_eq,quarterTurn_circle]
  simpa only [one_smul] using source_radial_angular_det 1 θ

theorem normalFrameDet_smul_right (u v : E2) (a : ℝ) :
    normalFrameDet u (a • v)=a*normalFrameDet u v := by
  simp only [normalFrameDet_eq,sourceFrameDet,Matrix.det_fin_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,PiLp.smul_apply]
  ring

theorem nativeCover_radial_derivative (n : ℕ) {p : ℝ×ℝ} (hp : 0<p.1) :
    fderiv ℝ (coverMap n) (polarPoint p) (circlePoint (Circle.exp p.2))=
      circlePoint (Circle.exp ((n:ℝ)*p.2)) := by
  have h := coverMap_fderiv_polar n hp (1,0)
  rw [(coveredPolar_hasFDerivAt (n:ℝ) p).fderiv] at h
  simpa [polarDerivative_apply,angleCover_apply] using h

theorem nativeCover_angular_derivative (n : ℕ) {p : ℝ×ℝ} (hp : 0<p.1) :
    fderiv ℝ (coverMap n) (polarPoint p)
      (quarterTurn (circlePoint (Circle.exp p.2)))=
      (n:ℝ) • quarterTurn (circlePoint (Circle.exp ((n:ℝ)*p.2))) := by
  have h := coverMap_fderiv_polar n hp (0,p.1⁻¹)
  rw [(coveredPolar_hasFDerivAt (n:ℝ) p).fderiv] at h
  have hr : p.1*((n:ℝ)*p.1⁻¹)=(n:ℝ) := by field_simp
  simpa [polarDerivative_apply,angleCover_apply,hr,ne_of_gt hp] using h

theorem actualNativeCover_det_fderiv (n : ℕ) (v : E2) (hv : v≠0) :
    (fderiv ℝ (coverMap n) v).det=(n:ℝ) := by
  let p : ℝ×ℝ := (‖v‖,(normalComplexCLM v).arg)
  have hp : 0<p.1 := norm_pos_iff.mpr hv
  have h := normalFrameDet_map (fderiv ℝ (coverMap n) (polarPoint p))
    (circlePoint (Circle.exp p.2)) (quarterTurn (circlePoint (Circle.exp p.2)))
  rw [nativeCover_radial_derivative n hp,nativeCover_angular_derivative n hp,
    normalFrameDet_smul_right,nativePolarFrame_det,nativePolarFrame_det,mul_one,mul_one] at h
  have he : polarPoint p=v := polarPoint_norm_arg v
  rw [he] at h
  exact h.symm

theorem actualNativeCover_orientation_positive (n : ℕ) (hn : 0<n)
    (v : E2) (hv : v≠0) : 0<(fderiv ℝ (coverMap n) v).det := by
  rw [actualNativeCover_det_fderiv n v hv]
  exact_mod_cast hn

#print axioms actualNativeCover_det_fderiv
#print axioms actualNativeCover_orientation_positive
end KnotHolonomy.ContractRevision20261109.SourceNativeCoverOrientation
