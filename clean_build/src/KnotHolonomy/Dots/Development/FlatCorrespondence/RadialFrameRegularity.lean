import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialFlatnessCancellation

/-!
# Smooth bootstrap of the actual radial matrix frame

The proved endpoint PDE expresses the actual derivative using the smooth form
and the frame itself. The native C^n successor criterion therefore bootstraps
the actual constructed differentiable frame to C∞, without a smooth-flow theorem.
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

/-- The actual matrix frame PDE upgrades genuine differentiability to smoothness
on its actual open domain, by induction on native differentiability order. -/
theorem matrixFrame_contDiffOn_of_parallelPDE
    (A : E → E →L[ℝ] Matrix2) (U : E → Matrix2) {S : Set E} (hS : IsOpen S)
    (hA : ContDiffOn ℝ ∞ A S) (hU : ∀ x ∈ S, DifferentiableAt ℝ U x)
    (hPDE : ∀ x ∈ S, ∀ v : E, fderiv ℝ U x v = -(A x v * U x)) :
    ContDiffOn ℝ ∞ U S := by
  have hd (x : E) (hx : x ∈ S) : fderiv ℝ U x =
      -((matrixLeftMultiplication.flip (U x)).comp (A x)) := by
    apply ContinuousLinearMap.ext
    intro v
    exact hPDE x hx v
  have hUd : DifferentiableOn ℝ U S := fun x hx => (hU x hx).differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hUd.continuousOn
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by simp]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr
    refine ⟨hUd, ?_, ?_⟩
    · simp
    · have hl : ContDiff ℝ n (fun Q : Matrix2 => matrixLeftMultiplication.flip Q) :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Matrix2)
          (F := Matrix2 →L[ℝ] Matrix2) matrixLeftMultiplication.flip
      have hc := ((hl.comp_contDiffOn ih).clm_comp (hA.of_le (by simp))).neg
      exact hc.congr (fun x hx => hd x hx)

/-- The actual radial endpoint frame is genuinely smooth on the constructed ball. -/
theorem radialVolterraEndpoint_contDiffOn
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (a : E) (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W)
    (hsmall : ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2)
    (hflat : ∀ y ∈ W, ∀ u v : E, matrixFormCurvature A y u v = 0) :
    ContDiffOn ℝ ∞ (fun y => radialVolterraSolution A hA.continuousOn a r hr hrW y 1) (ball a r) := by
  apply matrixFrame_contDiffOn_of_parallelPDE A _ isOpen_ball (hA.mono hrW)
  · intro x hx
    exact (radialVolterraSolution_parameter_hasFDerivAt A hW hA a r hr hrW hsmall hx 1).differentiableAt
  · intro x hx v
    exact radialVolterraEndpoint_fderiv A hW hA a r hr hrW hsmall hsu hflat hx v

/-- Actual local nonabelian Poincaré frame existence, constructed from the genuine
small radial matrix ODE with full SU2 invariants, proved parameter variation,
curvature cancellation, and smooth bootstrap. -/
theorem exists_local_smooth_SU2_parallel_matrixFrame
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2)
    (hflat : ∀ y ∈ W, ∀ u v : E, matrixFormCurvature A y u v = 0)
    {a : E} (ha : a ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ W ∧ ∃ U : E → Matrix2,
      ContDiffOn ℝ ∞ U (ball a r) ∧
      (∀ x ∈ ball a r, U x ∈ SU2) ∧
      (∀ x ∈ ball a r, ∀ v : E, fderiv ℝ U x v = -(A x v * U x)) := by
  obtain ⟨r, hr, hrW, hsmall⟩ := exists_uniformlySmall_radialBall A hW hA.continuousOn ha
  refine ⟨r, hr, hrW, (fun y => radialVolterraSolution A hA.continuousOn a r hr hrW y 1),
    radialVolterraEndpoint_contDiffOn A hW hA a r hr hrW hsmall hsu hflat, ?_, ?_⟩
  · intro x hx
    exact radialVolterraSolution_mem_SU2 A hA.continuousOn a r hr hrW hsmall hsu hx 1
  · intro x hx v
    exact radialVolterraEndpoint_fderiv A hW hA a r hr hrW hsmall hsu hflat hx v

end KnotHolonomy.Dots.Development.FlatCorrespondence
