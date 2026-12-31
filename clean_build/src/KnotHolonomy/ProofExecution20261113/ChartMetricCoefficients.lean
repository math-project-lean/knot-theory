import KnotHolonomy.FullContracts20261013.CovariantSobolev
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open scoped BigOperators ContDiff
run_cmd Lean.logInfo "CHART_METRIC:BEGIN_NOT_PASS"
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module
open scoped Topology ContDiff Manifold Matrix
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

namespace KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

-- BOUNDARY: actual inverse chart derivative on the actual target.
theorem inverseChart_invertible (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := a) hx
  simpa only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

def inverseChartEquiv (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    TangentSpace 𝓘(ℝ, Model n) x ≃L[ℝ]
      TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x) :=
  Classical.choose (inverseChart_invertible a x hx)

theorem inverseChartEquiv_value :
    (inverseChartEquiv (n := n) (M := M)) =
      (fun (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) =>
        Classical.choose (inverseChart_invertible a x hx)) := rfl

theorem inverseChartEquiv_map (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    (inverseChartEquiv a x hx : TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x)) =
      mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x :=
  Classical.choose_spec (inverseChart_invertible a x hx)

def actualChartBasis (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    Basis (Fin n) ℝ (TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.trans
      (inverseChartEquiv a x hx)).toLinearEquiv)

theorem actualChartBasis_value :
    (actualChartBasis (n := n) (M := M)) =
      (fun (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) =>
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
          (((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.trans
            (inverseChartEquiv a x hx)).toLinearEquiv)) := rfl

theorem actualChartBasis_apply (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    actualChartBasis a x hx i = chartFrame a x i := by
  simp only [actualChartBasis, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  change (inverseChartEquiv a x hx : TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x)) _ = _
  rw [inverseChartEquiv_map]
  rfl

run_cmd Lean.logInfo "CHART_METRIC:BASIS_BOUNDARY_NOT_PASS"
-- BOUNDARY: literal metric entries and their chart-target regularity.
theorem chartMetric_symmetric (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (i j : Fin n) : chartMetric g a x i j = chartMetric g a x j i :=
  g.symmetric _ _ _

theorem chartMetric_smooth (g : SmoothMetric (n := n) M) (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x : Model n => chartMetric g a x i j)
      (extChartAt (𝓡 n) a).target :=
  g.coefficients_smooth a i j

theorem chartMetric_bilinear (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (v w : Fin n → ℝ) :
    (∑ i, ∑ j, chartMetric g a x i j * v i * w j) =
      g.tensor ((extChartAt (𝓡 n) a).symm x)
        (∑ i, v i • chartFrame a x i) (∑ j, w j • chartFrame a x j) := by
  simp only [chartMetric, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem chartMetric_positive (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, chartMetric g a x i j * v i * v j := by
  rw [chartMetric_bilinear]
  apply g.positive
  intro hz
  have hz' : (∑ i, v i • actualChartBasis a x hx i) = 0 := by
    simpa only [actualChartBasis_apply] using hz
  have hzero : (actualChartBasis a x hx).equivFun.symm v = 0 := by
    simpa only [Basis.equivFun_symm_apply] using hz'
  apply hv
  apply (actualChartBasis a x hx).equivFun.symm.injective
  simpa only [map_zero] using hzero

run_cmd Lean.logInfo "CHART_METRIC:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
