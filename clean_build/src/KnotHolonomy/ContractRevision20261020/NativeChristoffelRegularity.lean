import KnotHolonomy.ContractRevision20261020.PositiveWeightChartMetric
import Mathlib.Topology.Instances.Matrix

/-! Regularity of the ORIGINAL coordinate inverse metric and Christoffel
formula, throughout each fixed actual chart. Positivity of the determinant is
derived from the original metric; no inverse-metric regularity is postulated. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : SmoothMetric (n := n) M)

theorem nativeInverseChartMetric_continuousOn (q : M) :
    ContinuousOn (fun z => (chartMetric g q z)⁻¹) (extChartAt (𝓡 n) q).target := by
  intro z hz
  have hdet : ContinuousAt Ring.inverse (chartMetric g q z).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (actualChartMetric_det_pos g q z hz).ne'
  exact (continuousAt_matrix_inv (chartMetric g q z) hdet).comp_continuousWithinAt
    (actualChartMetric_continuousOn g q z hz)

/-- These are exactly the lower-order coefficients in the original
WeakCovariantDerivative definition. -/
theorem nativeChristoffel_continuousOn (q : M) (out i j : Fin n) :
    ContinuousOn (fun z => christoffel g q z out i j) (extChartAt (𝓡 n) q).target := by
  have htarget := isOpen_extChartAt_target (I := 𝓡 n) q
  have hD (a b v : Fin n) : ContinuousOn
      (fun z => fderiv ℝ (fun y => chartMetric g q y a b) z
        (EuclideanSpace.basisFun (Fin n) ℝ v)) (extChartAt (𝓡 n) q).target :=
    ((g.coefficients_smooth q a b).continuousOn_fderiv_of_isOpen htarget (by simp)).clm_apply continuousOn_const
  have hI (a b : Fin n) : ContinuousOn
      (fun z => (chartMetric g q z)⁻¹ a b) (extChartAt (𝓡 n) q).target :=
    continuousOn_pi.mp (continuousOn_pi.mp (nativeInverseChartMetric_continuousOn g q) a) b
  unfold christoffel
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro l hl
  exact (hI out l).mul (((hD l j i).add (hD i l j)).sub (hD i j l))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
