import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialCoefficientCalculus
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixVolterraOperator

/-!
# Actual radial coefficients in the compact-time Banach space

The genuine form and the proven radial ball construct continuous operator paths.
Outside that open ball the functions are totalized by zero; every analytic claim
is restricted to the ball. Uniform derivative continuity is derived from actual
joint continuity by compact-time currying.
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

/-- The actual continuous multiplication-operator path, on the supplied genuine ball. -/
def radialOperatorPath (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hA : ContinuousOn A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (x : E) : MatrixCoefficientPath := by
  classical
  exact if hx : x ∈ ball a r then
    ⟨fun t => matrixLeftMultiplication (radialCoefficient A a x t),
      matrixLeftMultiplication.continuous.comp
        ((radialCoefficient_continuousOn A hA a x
          (fun _ ht => hrW (radialPoint_mem_ball hr hx ht))).comp_continuous
          continuous_subtype_val (fun t => t.property))⟩
  else 0

@[simp] theorem radialOperatorPath_apply (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hA : ContinuousOn A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    {x : E} (hx : x ∈ ball a r) (t : I) :
    radialOperatorPath A hA a r hr hrW x t =
      matrixLeftMultiplication (radialCoefficient A a x t) := by
  simp only [radialOperatorPath, dite_eq_left hx]
  rfl

/-- The actual uniform operator bound gives a genuine supremum-norm coefficient bound. -/
theorem radialOperatorPath_norm_le (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hA : ContinuousOn A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ ball a r) : ‖radialOperatorPath A hA a r hr hrW x‖ ≤ 1 / 2 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  intro t
  rw [radialOperatorPath_apply A hA a r hr hrW hx]
  exact hsmall x hx t t.property

/-- The actual endpoint-derivative path, constructed from the literal derivative of A. -/
def radialOperatorDerivativePath (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W)
    (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W) (x : E) :
    C(I, E →L[ℝ] (Matrix2 →L[ℝ] Matrix2)) := by
  classical
  exact if hx : x ∈ ball a r then
    ⟨fun t => matrixLeftMultiplication.comp (radialCoefficientParameterDerivative A a x t),
      continuous_const.clm_comp
        ((radialCoefficientParameterDerivative_uncurry_continuousOn A hW hA a).comp_continuous
          (continuous_const.prodMk continuous_subtype_val)
          (fun t => hrW (radialPoint_mem_ball hr hx t.property)))⟩
  else 0

@[simp] theorem radialOperatorDerivativePath_apply (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W)
    (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    {x : E} (hx : x ∈ ball a r) (t : I) :
    radialOperatorDerivativePath A hW hA a r hr hrW x t =
      matrixLeftMultiplication.comp (radialCoefficientParameterDerivative A a x t) := by
  simp only [radialOperatorDerivativePath, dite_eq_left hx]
  rfl

/-- The derivative path depends continuously on its genuine endpoint in the actual
compact-time supremum norm, obtained from joint continuity by currying. -/
theorem radialOperatorDerivativePath_continuousOn (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W)
    (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W) :
    ContinuousOn (radialOperatorDerivativePath A hW hA a r hr hrW) (ball a r) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have hc : Continuous (fun p : E × I => (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hd : ContinuousOn
      (fun p : E × I => radialCoefficientParameterDerivative A a p.1 p.2) (ball a r ×ˢ univ) :=
    (radialCoefficientParameterDerivative_uncurry_continuousOn A hW hA a).comp
      hc.continuousOn (fun p hp => hrW (radialPoint_mem_ball hr hp.1 p.2.property))
  have he : ContinuousOn
      (fun p : E × I => matrixLeftMultiplication.comp
        (radialCoefficientParameterDerivative A a p.1 p.2)) (ball a r ×ˢ univ) :=
    continuousOn_const.clm_comp hd
  apply he.congr
  intro p hp
  exact radialOperatorDerivativePath_apply A hW hA a r hr hrW hp.1 p.2

/-- Actual first endpoint derivative of the genuine compact-time radial coefficient.
All required uniformity is proved from the actual smooth form and its open domain. -/
theorem radialOperatorPath_hasFDerivAt (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W)
    (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    {x : E} (hx : x ∈ ball a r) :
    HasFDerivAt (radialOperatorPath A hA.continuousOn a r hr hrW)
      (continuousTimeDerivative (radialOperatorDerivativePath A hW hA a r hr hrW x)) x := by
  apply hasFDerivAt_continuousTimeFamily _ _ isOpen_ball ?_ hx
    ((radialOperatorDerivativePath_continuousOn A hW hA a r hr hrW).continuousAt
      (isOpen_ball.mem_nhds hx))
  intro y hy t
  have hAt : DifferentiableAt ℝ A (radialPoint a y t) :=
    ((hA _ (hrW (radialPoint_mem_ball hr hy t.property))).contDiffAt
      (hW.mem_nhds (hrW (radialPoint_mem_ball hr hy t.property)))).differentiableAt (by norm_num)
  have hd := (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Matrix2)
    (F := Matrix2 →L[ℝ] Matrix2) matrixLeftMultiplication).comp y
      (radialCoefficient_parameter_hasFDerivAt A a y t hAt)
  rw [radialOperatorDerivativePath_apply A hW hA a r hr hrW hy]
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact radialOperatorPath_apply A hA.continuousOn a r hr hrW hz t

end KnotHolonomy.Dots.Development.FlatCorrespondence
