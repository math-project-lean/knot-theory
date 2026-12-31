import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialCoefficientPath
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixVolterraTimeVariation

/-!
# The actual chosen radial SU2 solution and its parameter derivative

The same inverse-constructed continuous path has the literal radial ODE, full
SU2 invariants, and actual parameter derivatives. No independently chosen Picard
solution or desired derivative certificate enters this construction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Topology Metric Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual chosen compact-time radial matrix solution. -/
def radialVolterraSolution (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hA : ContinuousOn A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (x : E) : MatrixTimePath :=
  matrixVolterraSolution (radialOperatorPath A hA a r hr hrW x)

/-- The actual chosen solution satisfies the genuine radial matrix ODE. -/
theorem radialVolterraSolution_hasDerivWithinAt (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hA : ContinuousOn A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ ball a r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (matrixTimeExtend (radialVolterraSolution A hA a r hr hrW x))
      (-(radialCoefficient A a x t * matrixTimeExtend (radialVolterraSolution A hA a r hr hrW x) t))
      (Icc (0 : ℝ) 1) t := by
  have hb : ‖radialOperatorPath A hA a r hr hrW x‖ < 1 :=
    (radialOperatorPath_norm_le A hA a r hr hrW hsmall hx).trans_lt (by norm_num)
  have hd := matrixVolterraSolution_hasDerivWithinAt (radialOperatorPath A hA a r hr hrW x) hb ht
  simpa only [radialVolterraSolution, radialOperatorPath_apply A hA a r hr hrW hx,
    projIcc_of_mem zero_le_one ht, matrixLeftMultiplication_apply] using hd

/-- The actual chosen solution preserves the full SU2 group, including its center. -/
theorem radialVolterraSolution_mem_SU2 (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hA : ContinuousOn A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2)
    {x : E} (hx : x ∈ ball a r) (t : I) :
    radialVolterraSolution A hA a r hr hrW x t ∈ SU2 := by
  have hb : ‖radialOperatorPath A hA a r hr hrW x‖ < 1 :=
    (radialOperatorPath_norm_le A hA a r hr hrW hsmall hx).trans_lt (by norm_num)
  have hi : matrixTimeExtend (radialVolterraSolution A hA a r hr hrW x) 0 = 1 := by
    rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl, matrixTimeExtend_coe]
    exact matrixVolterraSolution_initial _ hb
  have hm := matrix_parallelODE_mem_SU2 (convex_Icc (0 : ℝ) 1)
    (radialCoefficient A a x) (matrixTimeExtend (radialVolterraSolution A hA a r hr hrW x))
    (fun s hs => hsu _ (hrW (radialPoint_mem_ball hr hx hs)) (x - a))
    (fun s hs => radialVolterraSolution_hasDerivWithinAt A hA a r hr hrW hsmall hx hs)
    (by norm_num) hi t.property
  simpa only [matrixTimeExtend_coe] using hm

/-- The genuine first endpoint-parameter derivative of the actual chosen solution,
at each actual time, including time one. The coefficient derivative is proved above. -/
theorem radialVolterraSolution_parameter_hasFDerivAt
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ ball a r) (t : I) :
    HasFDerivAt (fun y => radialVolterraSolution A hA.continuousOn a r hr hrW y t)
      ((ContinuousMap.evalCLM ℝ t).comp
        ((fderiv ℝ matrixVolterraSolution (radialOperatorPath A hA.continuousOn a r hr hrW x)).comp
          (continuousTimeDerivative (radialOperatorDerivativePath A hW hA a r hr hrW x)))) x := by
  exact matrixVolterraSolution_evaluation_hasFDerivAt _
    (radialOperatorPath_hasFDerivAt A hW hA a r hr hrW hx)
    ((radialOperatorPath_norm_le A hA.continuousOn a r hr hrW hsmall hx).trans_lt (by norm_num)) t

/-- The actual endpoint-direction derivative path, from the genuine Banach derivative. -/
def radialVolterraVariation (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (x v : E) : MatrixTimePath :=
  matrixVolterraVariation (radialOperatorPath A hA.continuousOn a r hr hrW x)
    (continuousTimeDerivative (radialOperatorDerivativePath A hW hA a r hr hrW x) v)

/-- Evaluation of the actual parameter derivative is exactly the chosen continuous
variation path; the equality follows from the proved native derivative theorem. -/
theorem radialVolterraSolution_fderiv_apply
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ ball a r) (t : I) (v : E) :
    fderiv ℝ (fun y => radialVolterraSolution A hA.continuousOn a r hr hrW y t) x v =
      radialVolterraVariation A hW hA a r hr hrW x v t := by
  rw [(radialVolterraSolution_parameter_hasFDerivAt A hW hA a r hr hrW hsmall hx t).fderiv]
  rfl

/-- The actual endpoint derivative path has its genuine time derivative, obtained
from the differentiated Volterra equation. The displayed forcing is the literal
derivative of A(a+t(x-a))(x-a), rather than an assumed mixed derivative. -/
theorem radialVolterraVariation_hasDerivWithinAt
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ ball a r) (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (matrixTimeExtend (radialVolterraVariation A hW hA a r hr hrW x v))
      (-(radialCoefficient A a x t *
          matrixTimeExtend (radialVolterraVariation A hW hA a r hr hrW x v) t) -
        (radialCoefficientParameterDerivative A a x t v) *
          matrixTimeExtend (radialVolterraSolution A hA.continuousOn a r hr hrW x) t)
      (Icc (0 : ℝ) 1) t := by
  have hb : ‖radialOperatorPath A hA.continuousOn a r hr hrW x‖ < 1 :=
    (radialOperatorPath_norm_le A hA.continuousOn a r hr hrW hsmall hx).trans_lt (by norm_num)
  have hd := matrixVolterraVariation_hasDerivWithinAt
    (radialOperatorPath A hA.continuousOn a r hr hrW x)
    (continuousTimeDerivative (radialOperatorDerivativePath A hW hA a r hr hrW x) v) hb ht
  simpa only [radialVolterraSolution, radialVolterraVariation, continuousTimeDerivative_apply,
    radialOperatorPath_apply A hA.continuousOn a r hr hrW hx,
    radialOperatorDerivativePath_apply A hW hA a r hr hrW hx,
    ContinuousLinearMap.comp_apply, projIcc_of_mem zero_le_one ht,
    matrixLeftMultiplication_apply] using hd

end KnotHolonomy.Dots.Development.FlatCorrespondence
