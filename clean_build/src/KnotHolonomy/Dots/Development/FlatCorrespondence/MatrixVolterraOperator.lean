import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixPathIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The actual small-coefficient Volterra operator on continuous matrix paths

Pointwise actual operator evaluation and the actual Bochner primitive construct
T_B u = -integral(Bu). Bounds prove invertibility of 1-T_B, with the fixed existing
operator norm. This is the specialized linear matrix ODE operator, not a general
parameter-dependent nonlinear flow package.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Metric MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The actual continuous multiplication-operator coefficient space on [0,1]. -/
abbrev MatrixCoefficientPath := C(I, Matrix2 →L[ℝ] Matrix2)

/-- Actual pointwise coefficient application, continuously linear in the matrix path. -/
def matrixPathApply (B : MatrixCoefficientPath) : MatrixTimePath →L[ℝ] MatrixTimePath :=
  (show MatrixTimePath →ₗ[ℝ] MatrixTimePath from {
    toFun := fun u => ⟨fun t => B t (u t), B.continuous.clm_apply u.continuous⟩
    map_add' := by
      intro u v
      apply ContinuousMap.ext
      intro t
      exact map_add (B t) (u t) (v t)
    map_smul' := by
      intro r u
      apply ContinuousMap.ext
      intro t
      exact map_smul (B t) r (u t)
  }).mkContinuous ‖B‖ (by
    intro u
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg B) (norm_nonneg u))).mpr
    intro t
    exact ((B t).le_opNorm (u t)).trans
      (mul_le_mul (B.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)))

@[simp] theorem matrixPathApply_apply (B : MatrixCoefficientPath) (u : MatrixTimePath) (t : I) :
    matrixPathApply B u t = B t (u t) := rfl

/-- The pointwise actual coefficient operator has its genuine supremum-norm bound. -/
theorem matrixPathApply_norm_le (B : MatrixCoefficientPath) : ‖matrixPathApply B‖ ≤ ‖B‖ := by
  apply (matrixPathApply B).opNorm_le_bound (norm_nonneg B)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg B) (norm_nonneg u))).mpr
  intro t
  exact ((B t).le_opNorm (u t)).trans
    (mul_le_mul (B.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

/-- Actual linear dependence of pointwise application on the coefficient path. -/
def matrixPathApplyLinear : MatrixCoefficientPath →ₗ[ℝ] (MatrixTimePath →L[ℝ] MatrixTimePath) where
  toFun := matrixPathApply
  map_add' := by
    intro B C
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousMap.ext
    intro t
    rfl
  map_smul' := by
    intro r B
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousMap.ext
    intro t
    rfl

/-- The actual coefficient-to-operator map is itself bounded real linear. -/
def matrixPathApplyCLM : MatrixCoefficientPath →L[ℝ] (MatrixTimePath →L[ℝ] MatrixTimePath) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) («σ» := RingHom.id ℝ)
    (E := MatrixCoefficientPath) (F := MatrixTimePath →L[ℝ] MatrixTimePath)
    matrixPathApplyLinear 1 (fun B => by
    change ‖matrixPathApply B‖ ≤ 1 * ‖B‖
    simpa only [one_mul] using matrixPathApply_norm_le B)

/-- The actual Volterra map, with the sign of the fundamental equation U'=-BU. -/
def matrixVolterra : MatrixCoefficientPath →L[ℝ] (MatrixTimePath →L[ℝ] MatrixTimePath) :=
  -(((ContinuousLinearMap.compL ℝ MatrixTimePath MatrixTimePath MatrixTimePath) matrixTimePrimitiveCLM).comp matrixPathApplyCLM)

@[simp] theorem matrixVolterra_apply (B : MatrixCoefficientPath) :
    matrixVolterra B = -(matrixTimePrimitiveCLM.comp (matrixPathApply B)) := rfl

/-- The actual operator bound that justifies the inverse construction. -/
theorem matrixVolterra_norm_le (B : MatrixCoefficientPath) : ‖matrixVolterra B‖ ≤ ‖B‖ := by
  rw [matrixVolterra_apply, ContinuousLinearMap.opNorm_neg]
  calc
    ‖matrixTimePrimitiveCLM.comp (matrixPathApply B)‖ ≤ ‖matrixTimePrimitiveCLM‖ * ‖matrixPathApply B‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖B‖ := mul_le_mul matrixTimePrimitiveCLM_norm_le (matrixPathApply_norm_le B)
      (ContinuousLinearMap.opNorm_nonneg (matrixPathApply B)) (by norm_num)
    _ = ‖B‖ := one_mul _

/-- Invertibility is proved from the actual bound, never supplied as a certificate. -/
theorem matrixVolterra_one_sub_isUnit (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    IsUnit (1 - matrixVolterra B) :=
  isUnit_one_sub_of_norm_lt_one (x := matrixVolterra B) ((matrixVolterra_norm_le B).trans_lt hB)

/-- The actual chosen continuous matrix solution candidate, defined by the native
operator inverse. Its equation is asserted only where invertibility is proved. -/
def matrixVolterraSolution (B : MatrixCoefficientPath) : MatrixTimePath :=
  Ring.inverse (1 - matrixVolterra B) (ContinuousMap.const I (1 : Matrix2))

/-- The actual chosen path solves its genuine bounded-operator equation. -/
theorem matrixVolterraSolution_equation (B : MatrixCoefficientPath) (hB : ‖B‖ < 1) :
    (1 - matrixVolterra B) (matrixVolterraSolution B) = ContinuousMap.const I (1 : Matrix2) := by
  have h := Ring.mul_inverse_cancel (1 - matrixVolterra B) (matrixVolterra_one_sub_isUnit B hB)
  exact congrArg (fun L : MatrixTimePath →L[ℝ] MatrixTimePath => L (ContinuousMap.const I (1 : Matrix2))) h

end KnotHolonomy.Dots.Development.FlatCorrespondence
