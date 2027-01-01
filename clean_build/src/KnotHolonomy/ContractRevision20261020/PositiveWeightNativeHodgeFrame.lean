import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoFormFrames
import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricContraction

/-!
The literal original Hodge formula is computed in the literal original metric
frame. The inverse Gram matrix, square-root determinant, original orientation
sign and original six-pair convention are retained throughout.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The sign already used by the original metric volume coefficient. -/
def nativeOrientationSign (q : ASDGeometry.Complement G) : ℝ :=
  if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then 1 else -1

theorem nativeOrientationSign_sq (q : ASDGeometry.Complement G) :
    (nativeOrientationSign G q)^2 = 1 := by
  unfold nativeOrientationSign
  split <;> norm_num

theorem nativeOrientationSign_abs (q : ASDGeometry.Complement G) :
    |nativeOrientationSign G q| = 1 := by
  unfold nativeOrientationSign
  split <;> norm_num

theorem nativeTangentCovector_frame (q : ASDGeometry.Complement G) (i j : Fin 4) :
    ASDGeometry.tangentCovector G q i (ASDGeometry.tangentFrame G q j) =
      if i = j then 1 else 0 := by
  change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)
    ((ASDGeometry.tangentCoordinates G q)
      ((ASDGeometry.tangentCoordinates G q).symm (EuclideanSpace.basisFun (Fin 4) ℝ j))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j

theorem nativeTwoFormBasis_frame (q : ASDGeometry.Complement G) (l k : Fin 6) :
    ASDGeometry.twoFormBasis G q l
      ![ASDGeometry.tangentFrame G q (ASDGeometry.pairFirst k),
        ASDGeometry.tangentFrame G q (ASDGeometry.pairSecond k)] =
      if l = k then 1 else 0 := by
  rw [ASDGeometry.twoFormBasis, realCovectorWedge_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    nativeTangentCovector_frame]
  fin_cases l <;> fin_cases k <;>
    norm_num [ASDGeometry.pairFirst, ASDGeometry.pairSecond]

variable (g : ASDGeometry.Metric G)

theorem nativeMetricGram_eq (q : ASDGeometry.Complement G) :
    ASDGeometry.metricGram G g q = CovariantSobolev.metricGram g q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rfl

/-- The original signed metric volume cancels the determinant of the actual
inverse-square-root frame matrix. The original orientation sign remains. -/
theorem nativeVolume_inverseSqrt_det (q : ASDGeometry.Complement G) :
    ASDGeometry.volumeCoefficient G g q *
      ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹).det =
        nativeOrientationSign G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let M := CovariantSobolev.metricGram g q
  let S := CFC.sqrt M
  have hSnonneg : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hSunit : IsUnit S := actualMetricGram_sqrt_isUnit g q
  have hSpos : S.PosDef := hSnonneg.posDef_iff_isUnit.mpr hSunit
  have hdet : 0 < S.det := hSpos.det_pos
  have hsq : S * S = M := CFC.sqrt_mul_sqrt_self M
    (actualMetricGram_posDef g q).posSemidef.nonneg
  have hMdet : M.det = S.det^2 := by
    rw [← hsq, Matrix.det_mul, pow_two]
  have hroot : Real.sqrt M.det = S.det := by rw [hMdet, Real.sqrt_sq hdet.le]
  change (nativeOrientationSign G q * Real.sqrt (ASDGeometry.metricGram G g q).det) *
    (S⁻¹).det = nativeOrientationSign G q
  rw [nativeMetricGram_eq]
  change (nativeOrientationSign G q * Real.sqrt M.det) * (S⁻¹).det = _
  rw [hroot, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_assoc,
    mul_inv_cancel₀ hdet.ne', mul_one]

section Form
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem nativeRaisedCoefficient_pair (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (k : Fin 6) :
    ASDGeometry.raisedCoefficient G g q A (ASDGeometry.pairFirst k)
      (ASDGeometry.pairSecond k) =
        actualTwoFormCoefficientPullback (ASDGeometry.metricGram G g q)⁻¹
          (actualTwoFormFrameCoefficient A (ASDGeometry.tangentFrame G q)) k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs : ((ASDGeometry.metricGram G g q)⁻¹)ᵀ =
      (ASDGeometry.metricGram G g q)⁻¹ := by
    rw [nativeMetricGram_eq]
    exact (actualMetricGram_posDef g q).inv.isHermitian.isSymm
  unfold ASDGeometry.raisedCoefficient
  rw [actualTwoForm_matrix_row_sum, hs]

/-- Direct evaluation of the original sum of original two-form basis
elements; its coefficient is exactly the original raised coefficient. -/
theorem nativeHodgeAt_computationalPair (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (k : Fin 6) :
    actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt G g q A)
      (ASDGeometry.tangentFrame G q) k =
        ASDGeometry.volumeCoefficient G g q •
          ASDGeometry.raisedCoefficient G g q A
            (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) := by
  simp [actualTwoFormFrameCoefficient, ASDGeometry.hodgeAt,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
    nativeTwoFormBasis_frame]

theorem nativeHodgeAt_computationalCoefficients (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt G g q A)
      (ASDGeometry.tangentFrame G q) =
        fun k => ASDGeometry.volumeCoefficient G g q •
          actualTwoFormCoefficientHodge
            (actualTwoFormCoefficientPullback (ASDGeometry.metricGram G g q)⁻¹
              (actualTwoFormFrameCoefficient A (ASDGeometry.tangentFrame G q))) k := by
  funext k
  rw [nativeHodgeAt_computationalPair, nativeRaisedCoefficient_pair]
  rfl

/-- Actual tensor evaluation on the original metric frame, with no abstract
replacement for either the tensor or the frame. -/
theorem nativeTwoForm_metricCoefficients (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    actualTwoFormFrameCoefficient A (CovariantSobolev.metricFrame g q) =
      actualTwoFormCoefficientPullback (CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹
        (actualTwoFormFrameCoefficient A (ASDGeometry.tangentFrame G q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  funext k
  change A ![∑ i : Fin 4,
      ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹ i (ASDGeometry.pairFirst k)) •
        ASDGeometry.tangentFrame G q i,
    ∑ i : Fin 4,
      ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹ i (ASDGeometry.pairSecond k)) •
        ASDGeometry.tangentFrame G q i] = _
  exact actualTwoForm_matrix_frame_apply A (ASDGeometry.tangentFrame G q) _ k

/-- The original Hodge operator acts in the original orthonormal metric frame
by the original complementary-pair permutation and original orientation sign.
The inverse metric and volume factors are proved to cancel from their literal
definitions, rather than assumed as an analytic input. -/
theorem nativeHodgeAt_metricCoefficients (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt G g q A)
      (CovariantSobolev.metricFrame g q) =
        fun k => nativeOrientationSign G q •
          actualTwoFormCoefficientHodge
            (actualTwoFormFrameCoefficient A (CovariantSobolev.metricFrame g q)) k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [nativeTwoForm_metricCoefficients, nativeHodgeAt_computationalCoefficients,
    actualTwoFormCoefficientPullback_smul, nativeMetricGram_eq,
    actualMetricGram_inv_inverseSqrt,
    actualTwoFormCoefficientPullback_hodge_inverseGram]
  funext k
  rw [smul_smul, nativeVolume_inverseSqrt_det, nativeTwoForm_metricCoefficients]

end Form

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
