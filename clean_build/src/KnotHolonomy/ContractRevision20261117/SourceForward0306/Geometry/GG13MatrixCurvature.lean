import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
import Mathlib.Analysis.Matrix.Normed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev End2 := SU2Model →L[ℝ] SU2Model

def formAction : (E4 →L[ℝ] Matrix2) →L[ℝ] (E4 →L[ℝ] End2) :=
  ContinuousLinearMap.compL ℝ E4 Matrix2 End2 matrixActionReal

def representedForm (A : E4 → E4 →L[ℝ] Matrix2) : E4 → E4 →L[ℝ] End2 :=
  fun x => formAction (A x)

def fundamentalOperatorCurvature (B : E4 → E4 →L[ℝ] End2)
    (x v w : E4) : End2 :=
  fderiv ℝ B x v w - fderiv ℝ B x w v +
    (B x v).comp (B x w) - (B x w).comp (B x v)

theorem representedForm_fderiv
    (A : E4 → E4 →L[ℝ] Matrix2) (x : E4) (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (representedForm A) x = formAction.comp (fderiv ℝ A x) := by
  have hc : HasFDerivAt (fun _ : E4 => matrixActionReal)
      (0 : E4 →L[ℝ] (Matrix2 →L[ℝ] End2)) x := hasFDerivAt_const _ _
  have hd := hc.clm_comp hA.hasFDerivAt
  convert hd.fderiv using 1 <;>
    first | rfl | (ext v w z; simp [representedForm, formAction,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply])


theorem representedForm_curvature
    (A : E4 → E4 →L[ℝ] Matrix2) (x : E4) (hA : DifferentiableAt ℝ A x)
    (v w : E4) :
    fundamentalOperatorCurvature (representedForm A) x v w =
      matrixActionReal (matrixFormCurvature A x v w) := by
  unfold fundamentalOperatorCurvature
  rw [representedForm_fderiv A x hA]
  simp only [ContinuousLinearMap.comp_apply, formAction, representedForm,
    ContinuousLinearMap.compL_apply, map_sub, map_add, matrixActionReal_mul,
    matrixFormCurvature]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature.representedForm_fderiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature.representedForm_curvature
