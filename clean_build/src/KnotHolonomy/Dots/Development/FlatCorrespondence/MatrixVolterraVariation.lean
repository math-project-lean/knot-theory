import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixVolterraEquation

/-!
# The specific first variation of the actual small Volterra matrix solution

The coefficient-to-solution derivative follows from native bounded-operator
inverse calculus on the actual constructed operator. Differentiating the genuine
operator equation gives the true parameter derivative in C([0,1],Matrix2).
Actual time variation will follow by FTC on that continuous derivative path;
no unsupported exchange of mixed derivatives is assumed.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Topology Metric MeasureTheory Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Native inverse calculus proves actual differentiability of the chosen matrix path
with respect to the continuous multiplication-operator coefficient. -/
theorem matrixVolterraSolution_differentiableAt (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    DifferentiableAt ℝ matrixVolterraSolution B := by
  obtain ⟨u, hu⟩ := matrixVolterra_one_sub_isUnit B hB
  have hi : ContDiffAt ℝ 1 Ring.inverse (1 - matrixVolterra B) := by
    rw [← hu]
    exact contDiffAt_ringInverse (R := MatrixTimePath →L[ℝ] MatrixTimePath) ℝ u
  have hVol : ContDiff ℝ 1 (fun C : MatrixCoefficientPath => matrixVolterra C) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (F := MatrixTimePath →L[ℝ] MatrixTimePath) matrixVolterra
  have ha : ContDiffAt ℝ 1 (fun C : MatrixCoefficientPath => (1 : MatrixTimePath →L[ℝ] MatrixTimePath) - matrixVolterra C) B :=
    contDiffAt_const.sub hVol.contDiffAt
  have hc := (hi.comp B ha).clm_apply (contDiffAt_const (c := ContinuousMap.const I (1 : Matrix2)))
  exact hc.differentiableAt (by norm_num)

/-- The genuine coefficient derivative solves its exact linearized operator equation. -/
theorem matrixVolterraSolution_derivative_equation
    (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) (H : MatrixCoefficientPath) :
    (1 - matrixVolterra B) (fderiv ℝ matrixVolterraSolution B H) =
      matrixVolterra H (matrixVolterraSolution B) := by
  have hv : HasFDerivAt (fun C : MatrixCoefficientPath => matrixVolterra C) matrixVolterra B :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (F := MatrixTimePath →L[ℝ] MatrixTimePath) matrixVolterra
  have ha : HasFDerivAt (fun C : MatrixCoefficientPath => (1 : MatrixTimePath →L[ℝ] MatrixTimePath) - matrixVolterra C) (-matrixVolterra) B :=
    HasFDerivAt.const_sub (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (F := MatrixTimePath →L[ℝ] MatrixTimePath) hv (1 : MatrixTimePath →L[ℝ] MatrixTimePath)
  have hu : HasFDerivAt matrixVolterraSolution (fderiv ℝ matrixVolterraSolution B) B :=
    (matrixVolterraSolution_differentiableAt B hB).hasFDerivAt
  have hp : HasFDerivAt
      (fun C : MatrixCoefficientPath => (1 - matrixVolterra C) (matrixVolterraSolution C))
      ((1 - matrixVolterra B).comp (fderiv ℝ matrixVolterraSolution B) +
        (-matrixVolterra).flip (matrixVolterraSolution B)) B :=
    HasFDerivAt.clm_apply (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (G := MatrixTimePath) (H := MatrixTimePath) ha hu
  have hnorm : ContinuousAt (fun C : MatrixCoefficientPath => ‖C‖) B :=
    (continuous_norm (E := MatrixCoefficientPath)).continuousAt
  have he : (fun C : MatrixCoefficientPath => (1 - matrixVolterra C) (matrixVolterraSolution C)) =ᶠ[𝓝 B]
      (fun _ => ContinuousMap.const I (1 : Matrix2)) := by
    filter_upwards [hnorm.eventually_lt (continuousAt_const (y := (1 : ℝ))) hB] with C hC
    exact matrixVolterraSolution_equation C hC
  have hz := (hp.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (ContinuousMap.const I (1 : Matrix2)) B)
  have hH := DFunLike.congr_fun hz H
  change (1 - matrixVolterra B) (fderiv ℝ matrixVolterraSolution B H) -
    matrixVolterra H (matrixVolterraSolution B) = 0 at hH
  exact sub_eq_zero.mp hH

/-- Genuine first parameter derivative after a genuinely differentiable coefficient map.
The actual radial coefficient-map differentiability must be proved separately. -/
theorem matrixVolterraSolution_comp_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coef : E → MatrixCoefficientPath) {x : E} {dcoef : E →L[ℝ] MatrixCoefficientPath}
    (hcoef : HasFDerivAt coef dcoef x) (hsmall : ‖coef x‖ < 1) :
    HasFDerivAt (fun y => matrixVolterraSolution (coef y))
      ((fderiv ℝ matrixVolterraSolution (coef x)).comp dcoef) x := by
  have hs : HasFDerivAt matrixVolterraSolution (fderiv ℝ matrixVolterraSolution (coef x)) (coef x) :=
    (matrixVolterraSolution_differentiableAt (coef x) hsmall).hasFDerivAt
  simpa only [Function.comp_def] using HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := MatrixCoefficientPath)
    (G := MatrixTimePath) x hs hcoef

/-- Endpoint/time evaluation of the true Banach-space parameter derivative is
an actual derivative of the actual evaluated matrix solution. -/
theorem matrixVolterraSolution_evaluation_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coef : E → MatrixCoefficientPath) {x : E} {dcoef : E →L[ℝ] MatrixCoefficientPath}
    (hcoef : HasFDerivAt coef dcoef x) (hsmall : ‖coef x‖ < 1) (t : I) :
    HasFDerivAt (fun y => matrixVolterraSolution (coef y) t)
      ((ContinuousMap.evalCLM ℝ t).comp ((fderiv ℝ matrixVolterraSolution (coef x)).comp dcoef)) x := by
  have he : HasFDerivAt (fun u : MatrixTimePath => u t) (ContinuousMap.evalCLM ℝ t) (matrixVolterraSolution (coef x)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixTimePath) (F := Matrix2)
      (ContinuousMap.evalCLM ℝ t)
  simpa only [Function.comp_def] using HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := MatrixTimePath)
    (G := Matrix2) x he (matrixVolterraSolution_comp_hasFDerivAt coef hcoef hsmall)

end KnotHolonomy.Dots.Development.FlatCorrespondence
