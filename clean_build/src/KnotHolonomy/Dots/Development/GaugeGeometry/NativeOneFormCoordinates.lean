import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointExterior
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeChartFrame
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePullback
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothGauge
import KnotHolonomy.Dots.Development.ManifoldConnections.SU2Inclusion

/-!
# Actual coordinate coefficients of the native covariant one-form derivative

The smooth one-form is the existing native Hom(TM,su2) section. Its matrix form
uses the sealed literal inclusion adapter. Genuine native chart fields and their
actual inverse-chart tangents identify D1 with the existing coordinate d_A form.
This bridge retains actual pointwise coordinate differentiability explicitly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace FiberBundle Filter Set
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Matrix inclusion of a smooth one-form contracted with a genuine chart
field agrees as a germ with the existing canonical coordinate pullback. -/
theorem nativeOneForm_chartField_matrix_eventuallyEq
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2))
    (a : M) {x : E} (hx : x ∈ (extChartAt I a).target) (w : E) :
    (fun y => (α ((extChartAt I a).symm y)
      (nativeChartCoordinateField I a w ((extChartAt I a).symm y)) : Matrix2)) =ᶠ[𝓝 x]
      (fun y => coordinatePullback I (su2FormToMatrix I α) (extChartAt I a).symm y w) := by
  filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hx] with y hy
  simp only [coordinatePullback_su2FormToMatrix_apply,
    nativeChartCoordinateField_inverseChart I a w hy]

/-- The genuine native covariant derivative of a one-form contraction is
exactly the existing local adjoint derivative of the actual matrix coefficient. -/
theorem nativeOneForm_chartField_covariantDerivative_matrix
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2))
    (a : M) {x : E} (hx : x ∈ (extChartAt I a).target) (u w : E) :
    (nativeAdjointConnection I A hA (fun q => α q (nativeChartCoordinateField I a w q))
      ((extChartAt I a).symm x) (nativeChartCoordinateField I a u ((extChartAt I a).symm x)) : Matrix2) =
    adjointCovariantDerivative (coordinatePullback I A (extChartAt I a).symm)
      (fun y => coordinatePullback I (su2FormToMatrix I α) (extChartAt I a).symm y w) x u := by
  have hφ : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I a).symm x :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := I) a).mem_nhds hx)).mdifferentiableAt (by simp)
  have hσ : MDifferentiableAt I 𝓘(ℝ, su2)
      (fun q => α q (nativeChartCoordinateField I a w q)) ((extChartAt I a).symm x) :=
    (mdifferentiableAt_trivial_section_iff I su2 _ _).mp
      (nativeOneForm_apply_mdifferentiableAt α
        ((nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp))
        ((nativeChartCoordinateField_contMDiffAt I a w ((extChartAt I a).map_target hx)).mdifferentiableAt (by norm_num)))
  have hc := coordinateNativeDerivative_pullback_section I A hA (extChartAt I a).symm
    (fun q => α q (nativeChartCoordinateField I a w q)) x u hφ hσ
  have hcomp : DifferentiableAt ℝ
      (fun y => α ((extChartAt I a).symm y)
        (nativeChartCoordinateField I a w ((extChartAt I a).symm y))) x := by
    convert (hσ.comp x hφ).differentiableAt using 1 <;> rfl
  have hmc := coordinateNativeDerivative_matrix_apply
    (coordinatePullback I A (extChartAt I a).symm)
    (fun q v => coordinatePullback_mem_su2 I A (extChartAt I a).symm q v (hA ((extChartAt I a).symm q)))
    (fun y => α ((extChartAt I a).symm y)
      (nativeChartCoordinateField I a w ((extChartAt I a).symm y))) x u hcomp
  have hm := (congrArg (fun Z : su2 => (Z : Matrix2)) hc).symm.trans hmc
  rw [← nativeChartCoordinateField_inverseChart I a u hx] at hm
  rw [hm]
  have he := nativeOneForm_chartField_matrix_eventuallyEq I α a hx w
  unfold adjointCovariantDerivative
  rw [he.fderiv_eq]
  exact congrArg (fun Z : Matrix2 =>
    fderiv ℝ (fun y => coordinatePullback I (su2FormToMatrix I α) (extChartAt I a).symm y w) x u +
      (coordinatePullback I A (extChartAt I a).symm x u * Z -
        Z * coordinatePullback I A (extChartAt I a).symm x u)) he.eq_of_nhds

/-- Actual native D1 on the true inverse-chart tangents equals the existing
coordinate covariant exterior derivative of the included native one-form. -/
theorem nativeSmoothD1_coordinatePullback_matrix
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2))
    (a : M) {x : E} (hx : x ∈ (extChartAt I a).target)
    (hC : DifferentiableAt ℝ (coordinatePullback I (su2FormToMatrix I α) (extChartAt I a).symm) x)
    (u w : E) :
    (nativeSmoothD1 (nativeAdjointConnection I A hA) α ((extChartAt I a).symm x)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) : Matrix2) =
      adjointExteriorDerivativeOne (coordinatePullback I A (extChartAt I a).symm)
        (coordinatePullback I (su2FormToMatrix I α) (extChartAt I a).symm) x u w := by
  have hf := nativeCovariantExteriorDerivative_apply (nativeAdjointConnection I A hA) α
    ((nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp))
    ((nativeChartCoordinateField_contMDiffAt I a u ((extChartAt I a).map_target hx)).mdifferentiableAt (by norm_num))
    ((nativeChartCoordinateField_contMDiffAt I a w ((extChartAt I a).map_target hx)).mdifferentiableAt (by norm_num))
  rw [nativeChartCoordinateField_mlieBracket I a u w ((extChartAt I a).map_target hx)] at hf
  simp only [map_zero, sub_zero] at hf
  have hm := congrArg (fun Z : su2 => (Z : Matrix2)) hf
  change (nativeSmoothD1 (nativeAdjointConnection I A hA) α ((extChartAt I a).symm x)
      (nativeChartCoordinateField I a u ((extChartAt I a).symm x))
      (nativeChartCoordinateField I a w ((extChartAt I a).symm x)) : Matrix2) =
    (nativeAdjointConnection I A hA (fun q => α q (nativeChartCoordinateField I a w q))
      ((extChartAt I a).symm x) (nativeChartCoordinateField I a u ((extChartAt I a).symm x)) : Matrix2) -
    (nativeAdjointConnection I A hA (fun q => α q (nativeChartCoordinateField I a u q))
      ((extChartAt I a).symm x) (nativeChartCoordinateField I a w ((extChartAt I a).symm x)) : Matrix2) at hm
  rw [nativeOneForm_chartField_covariantDerivative_matrix I A hA α a hx u w,
    nativeOneForm_chartField_covariantDerivative_matrix I A hA α a hx w u,
    nativeChartCoordinateField_inverseChart I a u hx,
    nativeChartCoordinateField_inverseChart I a w hx] at hm
  rw [adjointExteriorDerivativeOne_eq_adjoint _ _ x u w hC]
  exact hm

end KnotHolonomy.Dots.Development.GaugeGeometry
