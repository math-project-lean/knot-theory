import KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
import KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientAlgebra
import KnotHolonomy.ContractRevision20261020.NativeInverseMetricDerivative

/-!
SOURCE ONLY. Differentiate the actual original Hodge coefficient matrix in
one fixed genuine chart. Its signed-density factor and inverse-Gram factors
are the original objects. The resulting matrix derivative is the commutator
with the literal Levi-Civita two-slot correction.

This supplies a coefficient identity before the actual tensor-level
covariant-derivative/Hodge commutation theorem. It does not assert all-jet,
orbifold-core or completion preservation, and never differentiates the
old arbitrary preferred chart or bundle-frame selector.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open ActualSignedDensityDerivative ActualHodgeCoefficientAlgebra

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

/-- The induced two-slot matrix of the actual original Christoffel symbols. -/
def actualChartTwoFormConnectionCoefficient
    (a : ASDGeometry.Complement G) (z : Model 4) (direction : Fin 4) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  pairConnectionMatrix (fun r s => christoffel g a z r direction s)

/-- Exact fixed-chart derivative of the SAME hodgeAt coefficient matrix.
The signed-density derivative and inverse-metric compatibility are derived
suppliers, not new assumptions. The Christoffel sign convention agrees with
the two original negative covariant-slot corrections. -/
theorem actualChartHodgeCoefficient_directionalDerivative
    (a : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target) (direction : Fin 4) (k l : Fin 6) :
    fderiv ℝ (fun w => nativeChartHodgeCoefficient G g a w k l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ direction) =
      (∑ s : Fin 6, actualChartTwoFormConnectionCoefficient G g a z direction k s *
        nativeChartHodgeCoefficient G g a z s l) -
      ∑ s : Fin 6, nativeChartHodgeCoefficient G g a z k s *
        actualChartTwoFormConnectionCoefficient G g a z direction s l := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun w => (chartMetric g a w)⁻¹
  let C : Matrix (Fin 4) (Fin 4) ℝ := fun r s => christoffel g a z r direction s
  let v : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ direction
  have hH (i j : Fin 4) : DifferentiableAt ℝ (fun w => H w i j) z :=
    ((nativeInverseChartMetricCoefficient_contDiffOn g a i j).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hdH (i j : Fin 4) :
      fderiv ℝ (fun w => H w i j) z v = (-(C * H z + H z * Cᵀ)) i j := by
    rw [nativeInverseChartMetric_coordinate_derivative g a z hz direction i j]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, C, H]
    ring
  have hrho : DifferentiableAt ℝ (nativeChartSignedDensity G g a) z :=
    ((nativeChartSignedDensity_contDiffOn G g a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hminor : DifferentiableAt ℝ (fun w => hodgeMinorMatrix (H w) k l) z :=
    ((hH _ _).mul (hH _ _)).sub ((hH _ _).mul (hH _ _))
  have hdminor :
      fderiv ℝ (fun w => hodgeMinorMatrix (H w) k l) z v =
        hodgeMinorVariation (H z) (-(C * H z + H z * Cᵀ)) k l := by
    have hminorD : HasFDerivAt
        (fun w : Model 4 => hodgeMinorMatrix (H w) k l) _ z :=
      (((hH (ASDGeometry.pairFirst l)
          (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))).hasFDerivAt).mul
        (hH (ASDGeometry.pairSecond l)
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))).hasFDerivAt).sub
      (((hH (ASDGeometry.pairFirst l)
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))).hasFDerivAt).mul
        (hH (ASDGeometry.pairSecond l)
          (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))).hasFDerivAt)
    rw [hminorD.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hdH]
    unfold hodgeMinorVariation
    ring
  have hformula : (fun w => nativeChartHodgeCoefficient G g a w k l) =
      (fun w => nativeChartSignedDensity G g a w * hodgeMinorMatrix (H w) k l) := rfl
  have hdensity := actualChartSignedDensity_directionalDerivative G g a z hz direction
  have hdQ :
      fderiv ℝ (fun w => nativeChartHodgeCoefficient G g a w k l) z v =
        nativeChartSignedDensity G g a z *
          (Matrix.trace C * hodgeMinorMatrix (H z) k l +
            hodgeMinorVariation (H z) (-(C * H z + H z * Cᵀ)) k l) := by
    rw [hformula, fderiv_fun_mul hrho hminor]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [hdminor, hdensity]
    simp only [Matrix.trace, Matrix.diag, C]
    ring
  change fderiv ℝ (fun w => nativeChartHodgeCoefficient G g a w k l) z v = _
  rw [hdQ, hodgeMinorVariation_connection]
  simp only [mul_sub, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    change _ = pairConnectionMatrix C k s *
      (nativeChartSignedDensity G g a z * hodgeMinorMatrix (H z) s l)
    ring
  · apply Finset.sum_congr rfl
    intro s _
    change _ = (nativeChartSignedDensity G g a z * hodgeMinorMatrix (H z) k s) *
      pairConnectionMatrix C s l
    ring

#print axioms actualChartHodgeCoefficient_directionalDerivative
end KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientDerivative
