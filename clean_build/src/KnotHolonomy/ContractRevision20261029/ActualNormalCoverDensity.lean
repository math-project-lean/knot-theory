import KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
import KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume

/-!
The exact density of the SAME original smooth full-cover metric.
Its normal connection contributes a block triangular shear with determinant
one, so the full-cover Gram determinant equals the original surface Gram
determinant even on the axis. The actual identity-chart Riemannian density
is therefore the original cone integer times the original normal-coordinate
surface density. No independent volume law or new geometric input is used.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverMetricCoordinates NativeNormalCoverMetric
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricGram
open NativeConeVolumeDeterminant NativeNormalChartVolume
open NativeSmoothNormalCoverMetric NativeNormalCoverLeviCivita

/-- The original quarter-turn shear of the two normal coordinates.
Its four varying entries do not change its determinant. -/
def fullNormalShear (nu x y a₀ a₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1,0,0,0], ![0,1,0,0],
    ![-(a₀/nu)*y,-(a₁/nu)*y,1,0],
    ![(a₀/nu)*x,(a₁/nu)*x,0,1]]

theorem fullNormalShear_det (nu x y a₀ a₁ : ℝ) :
    (fullNormalShear nu x y a₀ a₁).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [fullNormalShear, Fin.sum_univ_succ, Matrix.det_fin_three]

/-- Exact factorization including the original normal connection. This
uses the actual full-cover metric, not a diagonal replacement metric. -/
theorem actualCoverMetricGram_factor
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    actualCoverMetricGram nu b a z =
      (fullNormalShear (nu : ℝ) (z 2) (z 3)
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1))).transpose *
      surfaceBlock (actualSurfaceGram b z) *
      fullNormalShear (nu : ℝ) (z 2) (z 3)
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  have hzero (p : Model 2) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm 0 =
        (0 : TangentSpace (𝓡 2) p) := rfl
  have hright (p : Model 2) (v : TangentSpace (𝓡 2) p) : b.tensor p v 0 = 0 :=
    map_zero (b.tensor p v)
  have hleft (p : Model 2) (v : TangentSpace (𝓡 2) p) : b.tensor p 0 v = 0 := by
    have h : b.tensor p 0 = 0 := map_zero (b.tensor p)
    exact congrArg (fun L : TangentSpace (𝓡 2) p →L[ℝ] ℝ => L v) h
  ext i j
  simp only [actualCoverMetricGram, actualCoverMetricTensor_apply, actualCoverMetricExtension,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [actualSurfaceGram, ASDGeometry.baseCoordinates, actualNormalProjection_coordinates,
      quarterTurn_apply,
      fullNormalShear, surfaceBlock, Matrix.mul_apply, Fin.sum_univ_succ,
      div_eq_mul_inv, hzero, hright, hleft, map_zero, zero_apply] <;> ring

/-- The determinant identity holds on the WHOLE normal model, including
the actual axis, and needs no positivity or regularity premise on a. -/
theorem actualCoverMetricGram_det
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (actualCoverMetricGram nu b a z).det = (actualSurfaceGram b z).det := by
  rw [actualCoverMetricGram_factor, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, fullNormalShear_det, surfaceBlock_det, one_mul, mul_one]

/-- Literal full-cover density versus the original normal-coordinate
density. The only numerical condition is the original positive cone
integer; the factor nu is retained. -/
theorem actualCoverMetricGram_sqrt_det
    (nu : ℕ) (hnu : 0 < nu) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Real.sqrt (actualCoverMetricGram nu b a z).det =
      (nu : ℝ) * actualNormalSurfaceDensity nu b z := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  rw [actualCoverMetricGram_det, actualNormalSurfaceDensity]
  field_simp [hn]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The exact density of the original smooth covering metric in its
literal preferred identity chart. The equality is valid at EVERY z,
including the axis, and at every identity-chart anchor q. -/
theorem actualAtlasCoverSmoothMetric_sqrt_det
    (s : Completion.Surface d) (q z : Model 4) :
    Real.sqrt (chartMetric (actualAtlasCoverSmoothMetric S hS s) q z).det =
      (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z := by
  rw [actualAtlasCoverSmoothMetric, actualSmoothNormalCoverMetric_chartMetric]
  exact actualCoverMetricGram_sqrt_det nu hS.metric.1
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z

#print axioms actualCoverMetricGram_factor
#print axioms actualCoverMetricGram_det
#print axioms actualCoverMetricGram_sqrt_det
#print axioms actualAtlasCoverSmoothMetric_sqrt_det

end KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity
end
