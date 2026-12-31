import KnotHolonomy.Dots.Development.HolonomyPerturbation.AffineTraceObservables

/-! Higher parameter smoothness of actual nonflat holonomy on genuine finite
coefficient neighborhoods. This is ordinary coefficient smoothness, not
transversality or Sobolev perturbation-gradient control. -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Topology Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The existing actual small Volterra inverse solution is genuinely smooth
in its original continuous operator-coefficient Banach space. -/
theorem smallVolterraSolution_contDiffAt (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    ContDiffAt ℝ ∞ matrixVolterraSolution B := by
  obtain ⟨u, hu⟩ := matrixVolterra_one_sub_isUnit B hB
  have hi : ContDiffAt ℝ ∞ Ring.inverse (1 - matrixVolterra B) := by
    rw [← hu]
    exact contDiffAt_ringInverse (R := MatrixTimePath →L[ℝ] MatrixTimePath) ℝ u
  have hv : ContDiff ℝ ∞ (fun C : MatrixCoefficientPath => matrixVolterra C) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (F := MatrixTimePath →L[ℝ] MatrixTimePath) matrixVolterra
  have ha : ContDiffAt ℝ ∞
      (fun C : MatrixCoefficientPath => (1 : MatrixTimePath →L[ℝ] MatrixTimePath) - matrixVolterra C) B :=
    contDiffAt_const.sub hv.contDiffAt
  exact (hi.comp B ha).clm_apply (contDiffAt_const (c := ContinuousMap.const I (1 : Matrix2)))

/-- Actual endpoint smoothness on the same fixed coefficient neighborhood. -/
theorem operatorSegmentEndpoint_contDiffAt (a h : ℝ) (B : MatrixCoefficientPath)
    (hsmall : |h| * ‖B‖ < 1) : ContDiffAt ℝ ∞ (operatorSegmentEndpoint a h) B := by
  have ho : ContDiffAt ℝ ∞ (fun C : MatrixCoefficientPath => operatorSegment a h C) B :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (F := MatrixCoefficientPath) (operatorSegment a h)).contDiffAt
  have hs := (smallVolterraSolution_contDiffAt (operatorSegment a h B)
    (operatorSegment_norm_lt_one a h B hsmall)).comp B ho
  exact (ContinuousMap.evalCLM ℝ (1 : I)).contDiff.contDiffAt.comp B hs

/-- The fixed chronological expression is genuinely smooth in the ambient
operator-coefficient norm. Its actual transport meaning is restricted to
matrix-left-multiplication coefficients as proved separately. -/
theorem subdivisionEndpoint_contDiffAt (h : ℝ) (B : MatrixCoefficientPath)
    (hsmall : |h| * ‖B‖ < 1) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun C => subdivisionEndpoint h C n) B := by
  induction n with
  | zero => exact contDiffAt_const
  | succ n ih =>
      have hs := operatorSegmentEndpoint_contDiffAt (n * h) h B hsmall
      have hl := matrixLeftMultiplication.contDiff.contDiffAt.comp B hs
      exact hl.clm_apply ih

/-- Genuine smoothness of actual full-SU2 holonomy for smooth coefficient
families. One subdivision is fixed on a neighborhood before applying calculus. -/
theorem nonflatMatrixHolonomy_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coef : E → MatrixTimePath) (hsu : ∀ x t, coef x t ∈ su2)
    {x : E} (hd : ContDiffAt ℝ ∞ coef x) :
    ContDiffAt ℝ ∞ (fun y => (nonflatMatrixHolonomy (coef y) (hsu y) : Matrix2)) x := by
  obtain ⟨n, hn, hs⟩ := exists_holonomy_subdivision (matrixMultiplicationPath (coef x))
  let h : ℝ := 1 / n
  have hh : 0 < h := one_div_pos.mpr hn
  have he : (n : ℝ) * h = 1 := by dsimp [h]; field_simp
  have hl : ContDiffAt ℝ ∞ (fun B : MatrixTimePath => matrixMultiplicationPathCLM B) (coef x) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := MatrixTimePath)
      (F := MatrixCoefficientPath) matrixMultiplicationPathCLM |>.contDiffAt
  have hm : ContDiffAt ℝ ∞ (fun y => matrixMultiplicationPath (coef y)) x := by
    simpa only [Function.comp_def] using!
      (ContDiffAt.comp (𝕜 := ℝ) (E := E) (F := MatrixTimePath)
        (G := MatrixCoefficientPath) x hl hd)
  have hp : ContDiffAt ℝ ∞ (fun y => subdivisionEndpoint h (matrixMultiplicationPath (coef y)) n) x := by
    simpa only [Function.comp_def] using!
      (ContDiffAt.comp (𝕜 := ℝ) (E := E) (F := MatrixCoefficientPath) (G := Matrix2) x
        (subdivisionEndpoint_contDiffAt h (matrixMultiplicationPath (coef x)) hs n) hm)
  have hnorm : ContinuousAt (fun C : MatrixCoefficientPath => ‖C‖) (matrixMultiplicationPath (coef x)) :=
    (continuous_norm (E := MatrixCoefficientPath)).continuousAt
  have hc : ContinuousAt (fun y => |h| * ‖matrixMultiplicationPath (coef y)‖) x :=
    continuousAt_const.mul (hnorm.comp (f := fun y : E => matrixMultiplicationPath (coef y)) hm.continuousAt)
  apply hp.congr_of_eventuallyEq
  filter_upwards [hc.eventually_lt continuousAt_const hs] with y hy
  exact (subdivisionEndpoint_eq_holonomy (coef y) (hsu y) hh hy n he).symm

end KnotHolonomy.Dots.Development.HolonomyPerturbation
