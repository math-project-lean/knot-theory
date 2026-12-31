import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialVolterraSolution
import KnotHolonomy.Dots.Development.GaugeGeometry.LocalGauge

/-!
# Curvature forcing for the actual chosen radial solution

The defect uses the actual endpoint derivative of the actual Volterra solution.
Its time equation follows from the previously proved differentiated integral
equation and the genuine coefficient chain rule. Thus curvature cancellation is
a theorem about the chosen solution, with no mixed-derivative certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Topology Metric Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual radial endpoint-derivative defect, before imposing flatness. -/
def radialVolterraDefect (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (x v : E) (t : ℝ) : Matrix2 :=
  matrixTimeExtend (radialVolterraVariation A hW hA a r hr hrW x v) t +
    (t • A (radialPoint a x t) v) *
      matrixTimeExtend (radialVolterraSolution A hA.continuousOn a r hr hrW x) t

/-- The correction coefficient has its literal actual time derivative. -/
theorem radialCorrection_hasDerivAt (A : E → E →L[ℝ] Matrix2)
    (a x v : E) (t : ℝ) (hA : DifferentiableAt ℝ A (radialPoint a x t)) :
    HasDerivAt (fun s : ℝ => s • A (radialPoint a x s) v)
      (A (radialPoint a x t) v + t • (fderiv ℝ A (radialPoint a x t) (x - a)) v) t := by
  have hc := (hA.hasFDerivAt.comp_hasDerivAt t (radialPoint_hasDerivAt a x t)).clm_apply
    (hasDerivAt_const t v)
  have hv : HasDerivAt (fun s : ℝ => A (radialPoint a x s) v)
      ((fderiv ℝ A (radialPoint a x t) (x - a)) v) t := by
    simpa only [Function.comp_def, map_zero, add_zero] using! hc
  simpa only [id_eq, one_smul, Pi.smul_apply, add_comm] using! (hasDerivAt_id t).smul hv

/-- The actual chosen defect satisfies Z' = -BZ + t F_A(x-a,v)U.
Every time and parameter derivative in this formula was derived on the chosen
Volterra path; in particular no interchange of mixed derivatives is assumed. -/
theorem radialVolterraDefect_hasDerivWithinAt
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ ball a r) (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (radialVolterraDefect A hW hA a r hr hrW x v)
      (-(radialCoefficient A a x t * radialVolterraDefect A hW hA a r hr hrW x v t) +
        t • (matrixFormCurvature A (radialPoint a x t) (x - a) v *
          matrixTimeExtend (radialVolterraSolution A hA.continuousOn a r hr hrW x) t))
      (Icc (0 : ℝ) 1) t := by
  have hAt : DifferentiableAt ℝ A (radialPoint a x t) :=
    ((hA _ (hrW (radialPoint_mem_ball hr hx ht))).contDiffAt
      (hW.mem_nhds (hrW (radialPoint_mem_ball hr hx ht)))).differentiableAt (by norm_num)
  have hU := radialVolterraSolution_hasDerivWithinAt A hA.continuousOn a r hr hrW hsmall hx ht
  have hJ := radialVolterraVariation_hasDerivWithinAt A hW hA a r hr hrW hsmall hx v ht
  have hC := (radialCorrection_hasDerivAt A a x v t hAt).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hd := hJ.add (matrix_hasDerivWithinAt_mul hC hU)
  apply hd.congr_deriv
  simp only [radialVolterraDefect, radialCoefficient, radialCoefficientParameterDerivative_apply,
    matrixFormCurvature, map_smul, ContinuousLinearMap.smul_apply,
    smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc]
  abel

end KnotHolonomy.Dots.Development.FlatCorrespondence
