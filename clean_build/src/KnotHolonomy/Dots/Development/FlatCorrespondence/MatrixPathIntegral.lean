import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixPicard
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UnitInterval

/-!
# The actual bounded Volterra primitive on continuous matrix paths

This is the real Bochner integral on the fixed compact unit interval, using the
existing matrix norm. Its linearity and norm bound are proved. This is the
specialized function space needed for the radial matrix ODE parameter variation.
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

/-- The actual native Banach space of continuous matrix paths on [0,1]. -/
abbrev MatrixTimePath := C(I, Matrix2)

/-- A genuine continuous real extension, constant outside the unit interval. -/
def matrixTimeExtend (u : MatrixTimePath) : C(ℝ, Matrix2) :=
  ⟨fun t => u (projIcc 0 1 zero_le_one t), u.continuous.comp continuous_projIcc⟩

@[simp] theorem matrixTimeExtend_coe (u : MatrixTimePath) (t : I) :
    matrixTimeExtend u (t : ℝ) = u t := by simp [matrixTimeExtend, projIcc_val]

/-- The genuine Bochner integral primitive, as an actual continuous matrix path. -/
def matrixTimePrimitive (u : MatrixTimePath) : MatrixTimePath := by
  refine ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), matrixTimeExtend u s, ?_⟩
  have hc : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, matrixTimeExtend u s) :=
    continuous_iff_continuousAt.mpr (fun t => ((matrixTimeExtend u).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  exact hc.comp continuous_subtype_val

@[simp] theorem matrixTimePrimitive_apply (u : MatrixTimePath) (t : I) :
    matrixTimePrimitive u t = ∫ s in (0 : ℝ)..(t : ℝ), matrixTimeExtend u s := rfl

@[simp] theorem matrixTimePrimitive_zeroTime (u : MatrixTimePath) : matrixTimePrimitive u 0 = 0 := by
  simp only [matrixTimePrimitive_apply, Set.Icc.coe_zero, intervalIntegral.integral_same]

/-- Actual integral linearity on continuous matrix paths. -/
def matrixTimePrimitiveLinear : MatrixTimePath →ₗ[ℝ] MatrixTimePath where
  toFun := matrixTimePrimitive
  map_add' u v := by
    apply ContinuousMap.ext
    intro t
    change (∫ s in (0 : ℝ)..(t : ℝ), matrixTimeExtend u s + matrixTimeExtend v s) =
      (∫ s in (0 : ℝ)..(t : ℝ), matrixTimeExtend u s) + (∫ s in (0 : ℝ)..(t : ℝ), matrixTimeExtend v s)
    exact intervalIntegral.integral_add ((matrixTimeExtend u).continuous.intervalIntegrable _ _)
      ((matrixTimeExtend v).continuous.intervalIntegrable _ _)
  map_smul' r u := by
    apply ContinuousMap.ext
    intro t
    change (∫ s in (0 : ℝ)..(t : ℝ), r • matrixTimeExtend u s) = r • (∫ s in (0 : ℝ)..(t : ℝ), matrixTimeExtend u s)
    exact intervalIntegral.integral_smul r _

/-- The actual primitive operator has norm at most one, directly from its actual integral. -/
theorem matrixTimePrimitive_norm_le (u : MatrixTimePath) : ‖matrixTimePrimitive u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (f := matrixTimeExtend u)
    (fun s _ => u.norm_coe_le_norm (projIcc 0 1 zero_le_one s))
  calc
    ‖matrixTimePrimitive u t‖ ≤ ‖u‖ * |(t : ℝ) - 0| := h
    _ ≤ ‖u‖ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg u) t.property.2

/-- The genuine bounded linear Volterra primitive; no integral operator is assumed. -/
def matrixTimePrimitiveCLM : MatrixTimePath →L[ℝ] MatrixTimePath :=
  matrixTimePrimitiveLinear.mkContinuous 1 (fun u => by
    change ‖matrixTimePrimitive u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using matrixTimePrimitive_norm_le u)

@[simp] theorem matrixTimePrimitiveCLM_apply (u : MatrixTimePath) :
    matrixTimePrimitiveCLM u = matrixTimePrimitive u := rfl

/-- The actual bounded operator estimate used for the small-coefficient inverse. -/
theorem matrixTimePrimitiveCLM_norm_le : ‖matrixTimePrimitiveCLM‖ ≤ 1 := by
  apply matrixTimePrimitiveCLM.opNorm_le_bound (by norm_num)
  intro u
  simpa only [one_mul, matrixTimePrimitiveCLM_apply] using matrixTimePrimitive_norm_le u

/-- Fundamental theorem of calculus for the actual real integral defining the path primitive. -/
theorem matrixTimePrimitive_real_hasDerivAt (u : MatrixTimePath) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ z in (0 : ℝ)..s, matrixTimeExtend u z) (matrixTimeExtend u t) t :=
  ((matrixTimeExtend u).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

end KnotHolonomy.Dots.Development.FlatCorrespondence
