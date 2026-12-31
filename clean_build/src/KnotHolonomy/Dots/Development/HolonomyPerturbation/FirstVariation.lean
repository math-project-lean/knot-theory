import KnotHolonomy.Dots.Development.HolonomyPerturbation.SubdivisionTransport

/-!
# Genuine Banach-coefficient first variation of actual nonflat holonomy

A fixed subdivision is retained on a genuine neighborhood of the coefficient.
The actual endpoint equals its smooth chronological expression there. This
proves differentiability of transport itself, rather than assuming it in data.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Actual linear conversion of matrix paths to multiplication-operator paths. -/
def matrixMultiplicationPathLinear : MatrixTimePath →ₗ[ℝ] MatrixCoefficientPath where
  toFun := matrixMultiplicationPath
  map_add' B C := by
    apply ContinuousMap.ext
    intro t
    exact map_add matrixLeftMultiplication (B t) (C t)
  map_smul' r B := by
    apply ContinuousMap.ext
    intro t
    exact map_smul matrixLeftMultiplication r (B t)

/-- Its actual operator bound uses the genuine left-multiplication CLM norm. -/
theorem matrixMultiplicationPath_norm_le (B : MatrixTimePath) :
    ‖matrixMultiplicationPath B‖ ≤ ‖matrixLeftMultiplication‖ * ‖B‖ := by
  apply (ContinuousMap.norm_le (matrixMultiplicationPath B)
    (mul_nonneg (norm_nonneg matrixLeftMultiplication) (norm_nonneg B))).mpr
  intro t
  exact (matrixLeftMultiplication.le_opNorm (B t)).trans
    (mul_le_mul_of_nonneg_left (B.norm_coe_le_norm t) (norm_nonneg _))

/-- Bounded linear conversion in the exact two existing compact-time norms. -/
def matrixMultiplicationPathCLM : MatrixTimePath →L[ℝ] MatrixCoefficientPath :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) («σ» := RingHom.id ℝ)
    (E := MatrixTimePath) (F := MatrixCoefficientPath) matrixMultiplicationPathLinear
    ‖matrixLeftMultiplication‖ matrixMultiplicationPath_norm_le

@[simp] theorem matrixMultiplicationPathCLM_apply (B : MatrixTimePath) :
    matrixMultiplicationPathCLM B = matrixMultiplicationPath B := rfl

/-- Every coefficient has a genuine fixed-subdivision neighborhood. -/
theorem exists_holonomy_subdivision (B : MatrixCoefficientPath) :
    ∃ n : ℕ, (0 : ℝ) < n ∧ |1 / (n : ℝ)| * ‖B‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖B‖ + 1)
  have hnp : (0 : ℝ) < n := by linarith [norm_nonneg B]
  refine ⟨n, hnp, ?_⟩
  rw [abs_of_pos (one_div_pos.mpr hnp), one_div, ← div_eq_inv_mul]
  exact (div_lt_one hnp).mpr (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Genuine first variation of actual full-SU2 holonomy for a differentiable
family of actual su2 coefficients. The derivative is an explicit finite
chronological product of true Volterra derivatives on one fixed neighborhood. -/
theorem nonflatMatrixHolonomy_hasFDerivAt
    (coef : E → MatrixTimePath) (hsu : ∀ x t, coef x t ∈ su2)
    {x : E} {dcoef : E →L[ℝ] MatrixTimePath} (hd : HasFDerivAt coef dcoef x)
    {h : ℝ} (hh : 0 < h) (hsmall : |h| * ‖matrixMultiplicationPath (coef x)‖ < 1)
    (n : ℕ) (hend : (n : ℝ) * h = 1) :
    HasFDerivAt (fun y => (nonflatMatrixHolonomy (coef y) (hsu y) : Matrix2))
      ((subdivisionEndpointDerivative h (matrixMultiplicationPath (coef x)) n).comp
        (matrixMultiplicationPathCLM.comp dcoef)) x := by
  have hl : HasFDerivAt (fun B : MatrixTimePath => matrixMultiplicationPathCLM B)
      matrixMultiplicationPathCLM (coef x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixTimePath)
      (F := MatrixCoefficientPath) matrixMultiplicationPathCLM
  have hm : HasFDerivAt (fun y => matrixMultiplicationPath (coef y))
      (matrixMultiplicationPathCLM.comp dcoef) x := by
    simpa only [Function.comp_def] using!
      (HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := MatrixTimePath)
        (G := MatrixCoefficientPath) x hl hd)
  have hp : HasFDerivAt (fun y => subdivisionEndpoint h (matrixMultiplicationPath (coef y)) n)
      ((subdivisionEndpointDerivative h (matrixMultiplicationPath (coef x)) n).comp
        (matrixMultiplicationPathCLM.comp dcoef)) x := by
    simpa only [Function.comp_def] using!
      (HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := MatrixCoefficientPath) (G := Matrix2) x
        (subdivisionEndpoint_hasFDerivAt h (matrixMultiplicationPath (coef x)) hsmall n) hm)
  have hn : ContinuousAt (fun C : MatrixCoefficientPath => ‖C‖)
      (matrixMultiplicationPath (coef x)) :=
    (continuous_norm (E := MatrixCoefficientPath)).continuousAt
  have hc : ContinuousAt (fun y => |h| * ‖matrixMultiplicationPath (coef y)‖) x :=
    continuousAt_const.mul (hn.comp (f := fun y : E => matrixMultiplicationPath (coef y)) hm.continuousAt)
  apply hp.congr_of_eventuallyEq
  filter_upwards [hc.eventually_lt continuousAt_const hsmall] with y hy
  exact (subdivisionEndpoint_eq_holonomy (coef y) (hsu y) hh hy n hend).symm

/-- Different valid fixed subdivisions produce the same actual parameter
first variation, by uniqueness of the genuine Fréchet derivative. -/
theorem nonflatMatrixHolonomy_derivative_subdivision_independent
    (coef : E → MatrixTimePath) (hsu : ∀ x t, coef x t ∈ su2)
    {x : E} {dcoef : E →L[ℝ] MatrixTimePath} (hd : HasFDerivAt coef dcoef x)
    {h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hsmall : |h| * ‖matrixMultiplicationPath (coef x)‖ < 1)
    (ksmall : |k| * ‖matrixMultiplicationPath (coef x)‖ < 1)
    (n m : ℕ) (hn : (n : ℝ) * h = 1) (hm : (m : ℝ) * k = 1) :
    (subdivisionEndpointDerivative h (matrixMultiplicationPath (coef x)) n).comp
        (matrixMultiplicationPathCLM.comp dcoef) =
      (subdivisionEndpointDerivative k (matrixMultiplicationPath (coef x)) m).comp
        (matrixMultiplicationPathCLM.comp dcoef) :=
  (nonflatMatrixHolonomy_hasFDerivAt coef hsu hd hh hsmall n hn).unique
    (nonflatMatrixHolonomy_hasFDerivAt coef hsu hd hk ksmall m hm)

/-- Differentiability needs no externally supplied smallness or subdivision;
a finite admissible subdivision is actually selected from the coefficient norm. -/
theorem nonflatMatrixHolonomy_differentiableAt
    (coef : E → MatrixTimePath) (hsu : ∀ x t, coef x t ∈ su2)
    {x : E} (hd : DifferentiableAt ℝ coef x) :
    DifferentiableAt ℝ (fun y => (nonflatMatrixHolonomy (coef y) (hsu y) : Matrix2)) x := by
  obtain ⟨n, hn, hs⟩ := exists_holonomy_subdivision (matrixMultiplicationPath (coef x))
  exact (nonflatMatrixHolonomy_hasFDerivAt coef hsu hd.hasFDerivAt
    (one_div_pos.mpr hn) hs n (by field_simp)).differentiableAt

/-- The genuine bounded real trace functional on the original Matrix2 norm. -/
def realMatrixTraceCLM : Matrix2 →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap

@[simp] theorem realMatrixTraceCLM_apply (U : Matrix2) :
    realMatrixTraceCLM U = (Matrix.trace U).re := rfl

/-- Genuine first variation of the real trace observable. -/
theorem nonflatMatrixTrace_hasFDerivAt
    (coef : E → MatrixTimePath) (hsu : ∀ x t, coef x t ∈ su2)
    {x : E} {dcoef : E →L[ℝ] MatrixTimePath} (hd : HasFDerivAt coef dcoef x)
    {h : ℝ} (hh : 0 < h) (hsmall : |h| * ‖matrixMultiplicationPath (coef x)‖ < 1)
    (n : ℕ) (hend : (n : ℝ) * h = 1) :
    HasFDerivAt (fun y => (Matrix.trace (nonflatMatrixHolonomy (coef y) (hsu y) : Matrix2)).re)
      (realMatrixTraceCLM.comp
        ((subdivisionEndpointDerivative h (matrixMultiplicationPath (coef x)) n).comp
          (matrixMultiplicationPathCLM.comp dcoef))) x :=
  realMatrixTraceCLM.hasFDerivAt.comp x
    (nonflatMatrixHolonomy_hasFDerivAt coef hsu hd hh hsmall n hend)

end KnotHolonomy.Dots.Development.HolonomyPerturbation
