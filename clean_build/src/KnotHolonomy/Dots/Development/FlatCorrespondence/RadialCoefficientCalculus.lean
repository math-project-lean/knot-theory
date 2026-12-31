import KnotHolonomy.Dots.Development.FlatCorrespondence.UniformRadialODE
import KnotHolonomy.Dots.Development.FlatCorrespondence.ContinuousTimeDerivative

/-!
# Actual first parameter derivative of the radial coefficient

All coefficients below are the literal evaluations of the supplied genuine local
matrix form. The derivative is computed from its actual Fréchet derivative.
The local-domain condition is retained; no global extension of the form is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Topology Metric Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal radial coefficient derivative with respect to its endpoint. -/
def radialCoefficientParameterDerivative (A : E → E →L[ℝ] Matrix2) (a x : E) (t : ℝ) :
    E →L[ℝ] Matrix2 :=
  (A (radialPoint a x t)) +
    ((fderiv ℝ A (radialPoint a x t)).comp (t • ContinuousLinearMap.id ℝ E)).flip (x - a)

@[simp] theorem radialCoefficientParameterDerivative_apply
    (A : E → E →L[ℝ] Matrix2) (a x v : E) (t : ℝ) :
    radialCoefficientParameterDerivative A a x t v =
      A (radialPoint a x t) v + (fderiv ℝ A (radialPoint a x t) (t • v)) (x - a) := rfl

/-- The endpoint derivative of the literal straight radial path. -/
theorem radialPoint_parameter_hasFDerivAt (a x : E) (t : ℝ) :
    HasFDerivAt (fun y => radialPoint a y t) (t • ContinuousLinearMap.id ℝ E) x := by
  simpa only [radialPoint, sub_zero, Pi.smul_apply, id_eq] using! (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a

/-- Chain and product rules give the actual endpoint derivative of the radial coefficient. -/
theorem radialCoefficient_parameter_hasFDerivAt (A : E → E →L[ℝ] Matrix2)
    (a x : E) (t : ℝ) (hA : DifferentiableAt ℝ A (radialPoint a x t)) :
    HasFDerivAt (fun y => radialCoefficient A a y t)
      (radialCoefficientParameterDerivative A a x t) x := by
  have hc := hA.hasFDerivAt.comp x (radialPoint_parameter_hasFDerivAt a x t)
  have hp := hc.clm_apply ((hasFDerivAt_id x).sub_const a)
  simpa only [radialCoefficient, radialCoefficientParameterDerivative,
    ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using! hp

/-- Actual joint smoothness of the radial position. -/
theorem radialPoint_uncurry_contDiff (a : E) :
    ContDiff ℝ ∞ (fun p : E × ℝ => radialPoint a p.1 p.2) := by
  unfold radialPoint
  fun_prop

/-- The legitimate joint parameter/time domain is open. -/
theorem radialCoefficient_domain_isOpen {W : Set E} (hW : IsOpen W) (a : E) :
    IsOpen {p : E × ℝ | radialPoint a p.1 p.2 ∈ W} :=
  hW.preimage (radialPoint_uncurry_contDiff a).continuous

/-- The literal coefficient is jointly smooth wherever the actual radial point lies
in the supplied smooth form's domain. -/
theorem radialCoefficient_uncurry_contDiffOn (A : E → E →L[ℝ] Matrix2)
    {W : Set E} (hA : ContDiffOn ℝ ∞ A W) (a : E) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => radialCoefficient A a p.1 p.2)
      {p : E × ℝ | radialPoint a p.1 p.2 ∈ W} := by
  exact (hA.comp (radialPoint_uncurry_contDiff a).contDiffOn (fun _ hp => hp)).clm_apply
    (contDiff_fst.sub contDiff_const).contDiffOn

/-- Continuity of the actual endpoint derivative is derived from the supplied smooth
form on its open domain. This is joint parameter/time continuity. -/
theorem radialCoefficientParameterDerivative_uncurry_continuousOn
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) :
    ContinuousOn (fun p : E × ℝ => radialCoefficientParameterDerivative A a p.1 p.2)
      {p : E × ℝ | radialPoint a p.1 p.2 ∈ W} := by
  have hc : ContinuousOn (fun p : E × ℝ => radialPoint a p.1 p.2)
      {p : E × ℝ | radialPoint a p.1 p.2 ∈ W} :=
    (radialPoint_uncurry_contDiff a).continuous.continuousOn
  have ha := hA.continuousOn.comp hc (fun _ hp => hp)
  have hd := (hA.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hc (fun _ hp => hp)
  have ht : ContinuousOn (fun p : E × ℝ => p.2 • ContinuousLinearMap.id ℝ E)
      {p : E × ℝ | radialPoint a p.1 p.2 ∈ W} :=
    (continuous_snd.smul continuous_const).continuousOn
  have hf := (ContinuousLinearMap.flipₗᵢ ℝ E E Matrix2).continuous.comp_continuousOn
    (hd.clm_comp ht)
  exact ha.add (hf.clm_apply ((continuous_fst.sub continuous_const).continuousOn))

end KnotHolonomy.Dots.Development.FlatCorrespondence
