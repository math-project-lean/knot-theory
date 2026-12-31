import KnotHolonomy.Dots.Development.HolonomyPerturbation.GlobalTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixVolterraVariation

/-!
# One fixed subdivision on a genuine coefficient-norm neighborhood

Restriction/reparametrization is a proved bounded linear map on the existing
operator-coefficient Banach space. The same subdivision is valid throughout
an open norm ball, so parameter variation never differentiates a pointwise
choice of subdivision. Matrix multiplication retains its genuine bounded map.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Topology unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Actual affine segment restriction, including the scalar time factor. -/
def operatorSegmentLinear (a h : ℝ) : MatrixCoefficientPath →ₗ[ℝ] MatrixCoefficientPath where
  toFun B := ⟨fun t => h • B (projIcc 0 1 zero_le_one (a + h * t)), by fun_prop⟩
  map_add' B C := by ext t U i j; simp [smul_add]
  map_smul' r B := by ext t U i j; simp [smul_smul, mul_comm]

/-- The true coefficient norm contracts by the absolute segment length. -/
theorem operatorSegmentLinear_norm_le (a h : ℝ) (B : MatrixCoefficientPath) :
    ‖operatorSegmentLinear a h B‖ ≤ |h| * ‖B‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg h) (norm_nonneg B))).mpr
  intro t
  change ‖h • B (projIcc 0 1 zero_le_one (a + h * t))‖ ≤ |h| * ‖B‖
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (B.norm_coe_le_norm _) (abs_nonneg h)

/-- The actual bounded coefficient map used by every fixed subdivision segment. -/
def operatorSegment (a h : ℝ) : MatrixCoefficientPath →L[ℝ] MatrixCoefficientPath :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) («σ» := RingHom.id ℝ)
    (E := MatrixCoefficientPath) (F := MatrixCoefficientPath)
    (operatorSegmentLinear a h) |h| (operatorSegmentLinear_norm_le a h)

@[simp] theorem operatorSegment_apply (a h : ℝ) (B : MatrixCoefficientPath) (t : I) :
    operatorSegment a h B t = h • B (projIcc 0 1 zero_le_one (a + h * t)) := rfl

/-- The operator-coefficient construction agrees with actual matrix time rescaling. -/
theorem operatorSegment_matrixMultiplicationPath (a h : ℝ) (B : MatrixTimePath) :
    operatorSegment a h (matrixMultiplicationPath B) =
      matrixSegmentCoefficient (matrixTimeExtend B) a h := by
  apply ContinuousMap.ext
  intro t
  change h • matrixLeftMultiplication (B (projIcc 0 1 zero_le_one (a + h * t))) =
    matrixLeftMultiplication (h • B (projIcc 0 1 zero_le_one (a + h * t)))
  exact (map_smul matrixLeftMultiplication h _).symm

/-- The admissible fixed-step coefficient domain is genuinely open. -/
theorem isOpen_subdivisionCoefficientDomain (h : ℝ) :
    IsOpen {B : MatrixCoefficientPath | |h| * ‖B‖ < 1} := by
  exact isOpen_lt (continuous_const.mul (continuous_norm (E := MatrixCoefficientPath))) continuous_const

/-- One strict norm bound controls every segment, at every start time. -/
theorem operatorSegment_norm_lt_one (a h : ℝ) (B : MatrixCoefficientPath)
    (hsmall : |h| * ‖B‖ < 1) : ‖operatorSegment a h B‖ < 1 :=
  (operatorSegmentLinear_norm_le a h B).trans_lt hsmall

/-- Actual endpoint of the existing Volterra solution on one fixed segment. -/
def operatorSegmentEndpoint (a h : ℝ) (B : MatrixCoefficientPath) : Matrix2 :=
  matrixVolterraSolution (operatorSegment a h B) 1

/-- The actual bounded derivative of this endpoint. -/
def operatorSegmentEndpointDerivative (a h : ℝ) (B : MatrixCoefficientPath) :
    MatrixCoefficientPath →L[ℝ] Matrix2 :=
  (ContinuousMap.evalCLM ℝ (1 : I)).comp
    ((fderiv ℝ matrixVolterraSolution (operatorSegment a h B)).comp (operatorSegment a h))

/-- Genuine Fréchet differentiation in the original operator-coefficient norm. -/
theorem operatorSegmentEndpoint_hasFDerivAt (a h : ℝ) (B : MatrixCoefficientPath)
    (hsmall : |h| * ‖B‖ < 1) :
    HasFDerivAt (operatorSegmentEndpoint a h) (operatorSegmentEndpointDerivative a h B) B :=
  matrixVolterraSolution_evaluation_hasFDerivAt (operatorSegment a h)
    (operatorSegment a h).hasFDerivAt (operatorSegment_norm_lt_one a h B hsmall) 1

/-- The literal chronological finite product. Off the matrix-left-multiplication
subspace this is only an ambient smooth extension, not a generic operator ODE. -/
def subdivisionEndpoint (h : ℝ) (B : MatrixCoefficientPath) : ℕ → Matrix2
  | 0 => 1
  | n + 1 => operatorSegmentEndpoint (n * h) h B * subdivisionEndpoint h B n

/-- The genuine recursive derivative of the finite chronological product. -/
def subdivisionEndpointDerivative (h : ℝ) (B : MatrixCoefficientPath) :
    ℕ → MatrixCoefficientPath →L[ℝ] Matrix2
  | 0 => 0
  | n + 1 => (matrixLeftMultiplication (operatorSegmentEndpoint (n * h) h B)).comp
      (subdivisionEndpointDerivative h B n) +
      (ContinuousLinearMap.flip (𝕜 := ℝ) (E := MatrixCoefficientPath) (F := Matrix2) (G := Matrix2)
        (matrixLeftMultiplication.comp (operatorSegmentEndpointDerivative (n * h) h B)))
        (subdivisionEndpoint h B n)

/-- Actual first variation on a single fixed open coefficient neighborhood,
with an explicit chronological product-rule derivative. -/
theorem subdivisionEndpoint_hasFDerivAt (h : ℝ) (B : MatrixCoefficientPath)
    (hsmall : |h| * ‖B‖ < 1) (n : ℕ) :
    HasFDerivAt (fun C => subdivisionEndpoint h C n) (subdivisionEndpointDerivative h B n) B := by
  induction n with
  | zero => exact hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix2) B
  | succ n ih =>
      have hs := operatorSegmentEndpoint_hasFDerivAt (n * h) h B hsmall
      have hl := matrixLeftMultiplication.hasFDerivAt.comp B hs
      simpa only [subdivisionEndpoint, subdivisionEndpointDerivative, Function.comp_def] using! hl.clm_apply ih

end KnotHolonomy.Dots.Development.HolonomyPerturbation
