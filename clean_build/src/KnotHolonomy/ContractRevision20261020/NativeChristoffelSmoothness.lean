import KnotHolonomy.ContractRevision20261020.NativeChristoffelRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Full smoothness of the literal fixed-chart Christoffel formula. The
determinant and adjugate are evaluated by their original finite formulas, so
no auxiliary matrix norm is substituted into a differentiability statement. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

theorem nativeDet_contDiffOn_of_coefficients {dim size : ℕ}
    (f : Model dim → Matrix (Fin size) (Fin size) ℝ) (U : Set (Model dim))
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun z => f z i j) U) :
    ContDiffOn ℝ ∞ (fun z => (f z).det) U := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ hσ
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i hi
  exact hf (σ i) i

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M)

theorem nativeChartMetricDet_contDiffOn (q : M) :
    ContDiffOn ℝ ∞ (fun z => (chartMetric g q z).det) (extChartAt (𝓡 n) q).target :=
  nativeDet_contDiffOn_of_coefficients _ _ (fun i j => g.coefficients_smooth q i j)

theorem nativeChartMetricAdjugate_contDiffOn (q : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (chartMetric g q z).adjugate i j)
      (extChartAt (𝓡 n) q).target := by
  simp_rw [Matrix.adjugate_apply]
  apply nativeDet_contDiffOn_of_coefficients (dim := n) (size := n)
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ite_eq_left ha]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_apply, ite_eq_right ha]
    simpa only [chartMetric] using g.coefficients_smooth q a b

theorem nativeInverseChartMetricCoefficient_contDiffOn (q : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (chartMetric g q z)⁻¹ i j)
      (extChartAt (𝓡 n) q).target := by
  have hdet := (nativeChartMetricDet_contDiffOn g q).inv
    (fun z hz => (actualChartMetric_det_pos g q z hz).ne')
  have h := hdet.mul (nativeChartMetricAdjugate_contDiffOn g q i j)
  simpa only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Pi.inv_apply] using h

theorem nativeInverseChartMetric_contDiffOn (q : M) :
    ContDiffOn ℝ ∞ (fun z => (chartMetric g q z)⁻¹) (extChartAt (𝓡 n) q).target := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact nativeInverseChartMetricCoefficient_contDiffOn g q i j

/-- All derivatives here are those of the original smooth metric in this
same fixed chart, on its actual open target. -/
theorem nativeChristoffel_contDiffOn (q : M) (out i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => christoffel g q z out i j) (extChartAt (𝓡 n) q).target := by
  have htarget := isOpen_extChartAt_target (I := 𝓡 n) q
  have hD (a b v : Fin n) : ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (fun y => chartMetric g q y a b) z
        (EuclideanSpace.basisFun (Fin n) ℝ v)) (extChartAt (𝓡 n) q).target :=
    ((g.coefficients_smooth q a b).fderiv_of_isOpen htarget (by simp)).clm_apply contDiffOn_const
  unfold christoffel
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro l hl
  exact (nativeInverseChartMetricCoefficient_contDiffOn g q out l).mul
    (((hD l j i).add (hD i l j)).sub (hD i j l))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
