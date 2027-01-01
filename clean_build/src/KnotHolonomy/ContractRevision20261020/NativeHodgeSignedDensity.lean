import KnotHolonomy.ContractRevision20261020.NativeComplementOrientation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Identification of the original Hodge volume factor with the actual
signed metric density in any genuine tangent basis, followed by its
smoothness in every fixed original coordinate chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeMetricCoordinates

section Scalar
theorem nativeScalarOrientationSign_mul_pos_right (w r : ℝ) (hr : 0 < r) :
    nativeScalarOrientationSign (w*r) = nativeScalarOrientationSign w := by
  have h : 0 < w*r ↔ 0 < w := mul_pos_iff_of_pos_right hr
  simp only [nativeScalarOrientationSign,h]

theorem nativeScalarOrientationSign_div (w r : ℝ) (hw : w ≠ 0) (hr : r ≠ 0) :
    nativeScalarOrientationSign (w*r) / r = nativeScalarOrientationSign w / |r| := by
  by_cases hp : 0 < r
  · rw [nativeScalarOrientationSign_mul_pos_right w r hp,abs_of_pos hp]
  · have hm : r < 0 := lt_of_le_of_ne (le_of_not_gt hp) hr
    by_cases hwp : 0 < w
    · have hprod : w*r < 0 := mul_neg_of_pos_of_neg hwp hm
      simp [nativeScalarOrientationSign,hwp,not_lt.mpr hprod.le,abs_of_neg hm,div_eq_mul_inv]
    · have hwm : w < 0 := lt_of_le_of_ne (le_of_not_gt hwp) hw
      have hprod : 0 < w*r := mul_pos_of_neg_of_neg hwm hm
      simp [nativeScalarOrientationSign,hwp,hprod,abs_of_neg hm]
end Scalar

section TopForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

theorem nativeTopForm_basis_change (omega : V [⋀^Fin 4]→L[ℝ] ℝ)
    (b e : Module.Basis (Fin 4) ℝ V) :
    omega e = omega b * (b.toMatrix e).det := by
  have h := congrArg (fun f : V [⋀^Fin 4]→ₗ[ℝ] ℝ => f e)
    (omega.toAlternatingMap.eq_smul_basis_det b)
  simpa only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,
    Module.Basis.det_apply,smul_eq_mul] using h
end TopForm

section Metric
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M)

theorem nativeTangentToMetricBasis_matrix (q : M) :
    (actualTangentBasis q).toMatrix (actualMetricBasis g q) =
      (CFC.sqrt (metricGram g q))⁻¹ := by
  let R : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt (metricGram g q))⁻¹
  ext i j
  rw [Module.Basis.toMatrix_apply,actualMetricBasis_apply]
  change (actualTangentBasis q).repr
    (∑ k : Fin n, R k j • actualTangentBasis q k) i = R i j
  exact congrFun ((actualTangentBasis q).repr_sum_self (fun k => R k j)) i

theorem nativeTangentToMetricBasis_det_pos (q : M) :
    0 < ((actualTangentBasis q).toMatrix (actualMetricBasis g q)).det := by
  rw [nativeTangentToMetricBasis_matrix]
  have hs : (CFC.sqrt (metricGram g q)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hp : (CFC.sqrt (metricGram g q)).PosDef :=
    hs.posDef_iff_isUnit.mpr (actualMetricGram_sqrt_isUnit g q)
  exact hp.inv.det_pos

theorem nativeActualBasisMetric_posDef (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q)) :
    ((actualMetricBilinear g q).toMatrix b).PosDef := by
  have h : (actualMetricBilinear g q).toQuadraticMap.PosDef := by
    intro v hv
    exact g.positive q v hv
  exact ((actualMetricBilinear g q).posDef_toQuadraticMap_iff_matrix b
    (actualMetricBilinear_symmetric g q)).mp h

theorem nativeActualBasisDensity_eq_inverse_abs_det (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q)) :
    Real.sqrt ((actualMetricBilinear g q).toMatrix b).det =
      1 / |(b.toMatrix (actualMetricBasis g q)).det| := by
  have hi := congrArg Matrix.det (actualMetricBasis_inverseGram g q b)
  have hsq : (((actualMetricBilinear g q).toMatrix b).det)⁻¹ =
      ((b.toMatrix (actualMetricBasis g q)).det)^2 := by
    simpa only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Matrix.det_mul,
      Matrix.det_transpose,pow_two] using hi
  have hr := congrArg Real.sqrt hsq
  rw [Real.sqrt_inv,Real.sqrt_sq_eq_abs] at hr
  rw [one_div,← hr,inv_inv]

end Metric

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

theorem nativeOrientationSign_eq_metricBasis (q : ASDGeometry.Complement G) :
    nativeOrientationSign G q = nativeScalarOrientationSign
      (ASDGeometry.orientationForm G q (actualMetricBasis g q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hc := nativeTopForm_basis_change (ASDGeometry.orientationForm G q)
    (actualTangentBasis q) (actualMetricBasis g q)
  rw [hc,nativeScalarOrientationSign_mul_pos_right _ _
    (nativeTangentToMetricBasis_det_pos g q)]
  rfl

/-- Exact signed density of the SAME original Hodge operator in an
arbitrary genuine basis. All orientation and metric factors are derived
from the original ambient form and the original positive metric. -/
theorem nativeHodgeBasisVolume_eq_signedDensity (q : ASDGeometry.Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) :
    nativeHodgeBasisVolume G g q b =
      nativeScalarOrientationSign (ASDGeometry.orientationForm G q b) *
        Real.sqrt ((actualMetricBilinear g q).toMatrix b).det := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hw := nativeTopForm_basis_ne_zero b (ASDGeometry.orientationForm G q)
    (nativeComplementOrientation_nonvanishing G q)
  unfold nativeHodgeBasisVolume
  rw [nativeOrientationSign_eq_metricBasis G g q,
    nativeTopForm_basis_change (ASDGeometry.orientationForm G q) b (actualMetricBasis g q),
    nativeScalarOrientationSign_div _ _ hw (nativeMetricBasisChange_det_ne_zero G g q b),
    nativeActualBasisDensity_eq_inverse_abs_det g q b]
  ring

def nativeChartSignedDensity (a : ASDGeometry.Complement G) (z : Model 4) : ℝ :=
  nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z) *
    Real.sqrt (chartMetric g a z).det

theorem nativeHodgeBasisVolume_chart (a : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    nativeHodgeBasisVolume G g ((extChartAt (𝓡 4) a).symm z)
      (actualChartTangentBasis a z hz) = nativeChartSignedDensity G g a z := by
  rw [nativeHodgeBasisVolume_eq_signedDensity]
  have hg : (actualMetricBilinear g ((extChartAt (𝓡 4) a).symm z)).toMatrix
      (actualChartTangentBasis a z hz) = chartMetric g a z := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply,actualChartTangentBasis_apply]
    rfl
  rw [hg]
  have he : (actualChartTangentBasis a z hz : Fin 4 →
      TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)) = chartFrame a z :=
    funext (actualChartTangentBasis_apply a z hz)
  rw [he]
  rfl

theorem nativeChartDensity_contDiffOn (a : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞ (fun z => Real.sqrt (chartMetric g a z).det)
      (extChartAt (𝓡 4) a).target :=
  (nativeChartMetricDet_contDiffOn g a).sqrt
    (fun z hz => (actualChartMetric_det_pos g a z hz).ne')

theorem nativeChartSignedDensity_contDiffOn (a : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞ (nativeChartSignedDensity G g a) (extChartAt (𝓡 4) a).target :=
  (nativeComplementOrientationSign_contDiffOn G a).mul (nativeChartDensity_contDiffOn G g a)

theorem nativeChartSignedDensity_ne_zero (a : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    nativeChartSignedDensity G g a z ≠ 0 := by
  apply mul_ne_zero
  · unfold nativeScalarOrientationSign
    split <;> norm_num
  · exact (actualChartDensity_pos g a z hz).ne'

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
