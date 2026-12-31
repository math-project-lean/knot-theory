import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialCurvatureForcing
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEUniqueness

/-!
# Actual radial flatness cancellation

Zero curvature kills the forcing in the actual endpoint-derivative defect.
Genuine matrix-ODE uniqueness, using the chosen full SU2 solution, then gives
the actual endpoint frame PDE. All objects are the previously constructed paths.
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

/-- The actual radial defect starts at zero. -/
theorem radialVolterraDefect_initial
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ ball a r) (v : E) :
    radialVolterraDefect A hW hA a r hr hrW x v 0 = 0 := by
  have hb : ‖radialOperatorPath A hA.continuousOn a r hr hrW x‖ < 1 :=
    (radialOperatorPath_norm_le A hA.continuousOn a r hr hrW hsmall hx).trans_lt (by norm_num)
  unfold radialVolterraDefect
  simp only [zero_smul, zero_mul, add_zero]
  rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl, matrixTimeExtend_coe]
  exact matrixVolterraVariation_initial _ _ hb

/-- Genuine flatness makes the actual defect vanish throughout the whole unit interval. -/
theorem radialVolterraDefect_eq_zero
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2)
    (hflat : ∀ y ∈ W, ∀ u v : E, matrixFormCurvature A y u v = 0)
    {x : E} (hx : x ∈ ball a r) (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialVolterraDefect A hW hA a r hr hrW x v t = 0 := by
  apply matrixODE_zero_solution (convex_Icc (0 : ℝ) 1) (radialCoefficient A a x)
    (matrixTimeExtend (radialVolterraSolution A hA.continuousOn a r hr hrW x))
    (radialVolterraDefect A hW hA a r hr hrW x v)
    (fun s hs => hsu _ (hrW (radialPoint_mem_ball hr hx hs)) (x - a))
    (fun s hs => radialVolterraSolution_hasDerivWithinAt A hA.continuousOn a r hr hrW hsmall hx hs)
    ?_ ?_ (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (radialVolterraDefect_initial A hW hA a r hr hrW hsmall hx v) ht
  · intro s hs
    rw [show s = ((⟨s, hs⟩ : I) : ℝ) from rfl, matrixTimeExtend_coe]
    exact radialVolterraSolution_mem_SU2 A hA.continuousOn a r hr hrW hsmall hsu hx ⟨s, hs⟩
  · intro s hs
    have hd := radialVolterraDefect_hasDerivWithinAt A hW hA a r hr hrW hsmall hx v hs
    simpa only [hflat _ (hrW (radialPoint_mem_ball hr hx hs)), zero_mul, smul_zero, add_zero] using hd

/-- The actual time-one matrix frame satisfies the full nonabelian first-order PDE. -/
theorem radialVolterraEndpoint_fderiv
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2)
    (hflat : ∀ y ∈ W, ∀ u v : E, matrixFormCurvature A y u v = 0)
    {x : E} (hx : x ∈ ball a r) (v : E) :
    fderiv ℝ (fun y => radialVolterraSolution A hA.continuousOn a r hr hrW y 1) x v =
      -(A x v * radialVolterraSolution A hA.continuousOn a r hr hrW x 1) := by
  rw [radialVolterraSolution_fderiv_apply A hW hA a r hr hrW hsmall hx]
  have hz := radialVolterraDefect_eq_zero A hW hA a r hr hrW hsmall hsu hflat hx v
    (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hrad : radialPoint a x 1 = x := by simp only [radialPoint, one_smul, add_sub_cancel]
  change matrixTimeExtend (radialVolterraVariation A hW hA a r hr hrW x v) 1 +
    ((1 : ℝ) • A (radialPoint a x 1) v) *
      matrixTimeExtend (radialVolterraSolution A hA.continuousOn a r hr hrW x) 1 = 0 at hz
  rw [show (1 : ℝ) = ((1 : I) : ℝ) from rfl, matrixTimeExtend_coe, matrixTimeExtend_coe] at hz
  simp only [Set.Icc.coe_one, hrad, one_smul] at hz
  exact eq_neg_of_add_eq_zero_left hz

end KnotHolonomy.Dots.Development.FlatCorrespondence
