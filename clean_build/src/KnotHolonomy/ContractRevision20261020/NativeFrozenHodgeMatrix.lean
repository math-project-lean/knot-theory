import KnotHolonomy.ContractRevision20261020.NativeFixedChartHodge
import KnotHolonomy.ContractRevision20261020.NativeFiniteCoefficientAction
import KnotHolonomy.ContractRevision20261020.NativeFrozenCoefficientCutoffs

/-! Freezing the SAME original Hodge matrix at an actual chart point.
The constant change matrix comes from the actual inverse square root of
the fixed metric Gram matrix. The variable defect vanishes at that point
and therefore has genuine compact extensions of arbitrarily small size. -/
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

def nativeHodgePairMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  fun k l => if ASDGeometry.complementaryPair k = l then 1 else 0

theorem nativeHodgePairMatrix_action {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : Fin 6 → W) :
    nativeCoefficientMatrixAction nativeHodgePairMatrix u =
      fun k => u (ASDGeometry.complementaryPair k) := by
  funext k
  simp [nativeCoefficientMatrixAction,nativeHodgePairMatrix]

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

/-- The SAME original coefficient function, with its finite matrix type
retained explicitly for matrix multiplication. -/
def nativeActualChartHodgeMatrix (a : ASDGeometry.Complement G) (z : Model 4) :
    Matrix (Fin 6) (Fin 6) ℝ := nativeChartHodgeCoefficient G g a z

def nativeFrozenChartFrameMatrix (a : ASDGeometry.Complement G) (z₀ : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ := (CFC.sqrt (chartMetric g a z₀))⁻¹

def nativeFrozenChartFrameInverse (a : ASDGeometry.Complement G) (z₀ : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ := CFC.sqrt (chartMetric g a z₀)

theorem nativeChartMetricSqrt_posDef (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) :
    (CFC.sqrt (chartMetric g a z₀)).PosDef := by
  have hM := actualChartMetric_posDef g a z₀ hz₀
  have hs : (CFC.sqrt (chartMetric g a z₀)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact hs.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff _ hM.posSemidef.nonneg).mpr hM.isUnit)

theorem nativeFrozenChartFrame_matrix_inverse (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) :
    nativeFrozenChartFrameMatrix G g a z₀ * nativeFrozenChartFrameInverse G g a z₀ = 1 ∧
    nativeFrozenChartFrameInverse G g a z₀ * nativeFrozenChartFrameMatrix G g a z₀ = 1 := by
  have hu : IsUnit (CFC.sqrt (chartMetric g a z₀)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (nativeChartMetricSqrt_posDef G g a z₀ hz₀).isUnit
  exact ⟨Matrix.nonsing_inv_mul _ hu,Matrix.mul_nonsing_inv _ hu⟩

theorem nativeChartMetric_inverse_frozenFrame (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) :
    (chartMetric g a z₀)⁻¹ =
      nativeFrozenChartFrameMatrix G g a z₀ * (nativeFrozenChartFrameMatrix G g a z₀)ᵀ := by
  let S := CFC.sqrt (chartMetric g a z₀)
  have hp : S.PosDef := nativeChartMetricSqrt_posDef G g a z₀ hz₀
  have hs : Sᵀ = S := hp.isHermitian.isSymm
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hsq : S*S = chartMetric g a z₀ :=
    CFC.sqrt_mul_sqrt_self _ (actualChartMetric_posDef g a z₀ hz₀).posSemidef.nonneg
  change (chartMetric g a z₀)⁻¹ = S⁻¹*(S⁻¹)ᵀ
  rw [Matrix.transpose_nonsing_inv,hs]
  apply Matrix.inv_eq_left_inv
  calc
    (S⁻¹*S⁻¹)*chartMetric g a z₀ = (S⁻¹*S⁻¹)*(S*S) := by rw [hsq]
    _ = S⁻¹*((S⁻¹*S)*S) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul S hu,Matrix.one_mul,Matrix.nonsing_inv_mul S hu]

theorem nativeChartDensity_frozenFrame_det (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) :
    nativeChartSignedDensity G g a z₀ * (nativeFrozenChartFrameMatrix G g a z₀).det =
      nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z₀) := by
  let S := CFC.sqrt (chartMetric g a z₀)
  have hp : S.PosDef := nativeChartMetricSqrt_posDef G g a z₀ hz₀
  have hsq : S*S = chartMetric g a z₀ :=
    CFC.sqrt_mul_sqrt_self _ (actualChartMetric_posDef g a z₀ hz₀).posSemidef.nonneg
  have hdet : (chartMetric g a z₀).det = S.det^2 := by
    rw [← hsq,Matrix.det_mul,pow_two]
  have hroot : Real.sqrt (chartMetric g a z₀).det = S.det := by
    rw [hdet,Real.sqrt_sq hp.det_pos.le]
  change (nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z₀) *
    Real.sqrt (chartMetric g a z₀).det) * (S⁻¹).det = _
  rw [hroot,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,mul_assoc,
    mul_inv_cancel₀ hp.det_pos.ne',mul_one]

theorem nativeChartHodgeCoefficient_action (a : ASDGeometry.Complement G) (z : Model 4)
    (u : Fin 6 → ℝ) :
    nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g a z) u =
      fun k => nativeChartSignedDensity G g a z • actualTwoFormCoefficientHodge
        (actualTwoFormCoefficientPullback (chartMetric g a z)⁻¹ u) k := by
  funext k
  simp only [nativeCoefficientMatrixAction,nativeChartHodgeCoefficient,
    actualTwoFormCoefficientHodge,actualTwoFormCoefficientPullback,Finset.smul_sum,mul_smul]

/-- At the frozen original metric point, its original Hodge matrix is
exactly the signed complementary-pair operator in the actual constant
inverse-Gram frame. -/
theorem nativeFrozenHodgeMatrix_intertwining (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) :
    nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g a z₀) *
        (nativeActualChartHodgeMatrix G g a z₀) =
      (nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z₀) •
        nativeHodgePairMatrix) * nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g a z₀) := by
  apply nativeCoefficientMatrixAction_ext
  intro u
  rw [nativeCoefficientMatrixAction_mul,nativeActualChartHodgeMatrix,nativeChartHodgeCoefficient_action,
    nativeCoefficientMatrixAction_mul,nativeCoefficientMatrixAction_smul,
    nativeHodgePairMatrix_action]
  change actualTwoFormCoefficientPullback (nativeFrozenChartFrameMatrix G g a z₀)
      (fun k => nativeChartSignedDensity G g a z₀ • actualTwoFormCoefficientHodge
        (actualTwoFormCoefficientPullback (chartMetric g a z₀)⁻¹ u) k) = _
  rw [actualTwoFormCoefficientPullback_smul,nativeChartMetric_inverse_frozenFrame G g a z₀ hz₀,
    actualTwoFormCoefficientPullback_hodge_inverseGram]
  funext k
  simp only [Pi.smul_apply,smul_smul,nativeChartDensity_frozenFrame_det G g a z₀ hz₀]
  rfl

def nativeFrozenHodgeDefectMatrix (a : ASDGeometry.Complement G) (z₀ z : Model 4) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g a z₀) *
    ((nativeActualChartHodgeMatrix G g a z₀)-
      (nativeActualChartHodgeMatrix G g a z)) *
      nativeExteriorTwoMatrix (nativeFrozenChartFrameInverse G g a z₀)

theorem nativeFrozenHodgeDefectMatrix_self (a : ASDGeometry.Complement G) (z₀ : Model 4) :
    nativeFrozenHodgeDefectMatrix G g a z₀ z₀ = 0 := by
  simp only [nativeFrozenHodgeDefectMatrix,sub_self,Matrix.mul_zero,Matrix.zero_mul]

theorem nativeFrozenHodgeDefectMatrix_contDiffOn (a : ASDGeometry.Complement G)
    (z₀ : Model 4) (i j : Fin 6) :
    ContDiffOn ℝ ∞ (fun z => nativeFrozenHodgeDefectMatrix G g a z₀ z i j)
      (extChartAt (𝓡 4) a).target := by
  simp only [nativeFrozenHodgeDefectMatrix,Matrix.mul_apply,Matrix.sub_apply,
    nativeActualChartHodgeMatrix]
  apply ContDiffOn.sum
  intro k hk
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro l hl
  exact contDiffOn_const.mul (contDiffOn_const.sub
    (nativeChartHodgeCoefficient_contDiffOn G g a l k))

/-- The exact variable defect equation for the SAME coefficient family
after the ONE fixed actual inverse-Gram frame change. -/
theorem nativeFrozenHodgeDefectMatrix_equation
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : ASDGeometry.Complement G) (z₀ z : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) a).target) (c : Fin 6 → W)
    (hASD : c + nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g a z) c = 0) :
    let u := nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g a z₀)) c
    u + nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z₀) •
      nativeCoefficientMatrixAction nativeHodgePairMatrix u =
        nativeCoefficientMatrixAction (nativeFrozenHodgeDefectMatrix G g a z₀ z) u := by
  let L := nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g a z₀)
  let B := nativeExteriorTwoMatrix (nativeFrozenChartFrameInverse G g a z₀)
  let u := nativeCoefficientMatrixAction L c
  have hBL : B*L = 1 := nativeExteriorTwoMatrix_inverse _ _
    (nativeFrozenChartFrame_matrix_inverse G g a z₀ hz₀).1
  have hBu : nativeCoefficientMatrixAction B u = c := by
    rw [← nativeCoefficientMatrixAction_mul,hBL,nativeCoefficientMatrixAction_one]
  have hfixed : nativeCoefficientMatrixAction L
      (nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g a z₀) c) =
      nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z₀) •
        nativeCoefficientMatrixAction nativeHodgePairMatrix u := by
    rw [← nativeCoefficientMatrixAction_mul]
    change nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g a z₀) *
        (nativeActualChartHodgeMatrix G g a z₀)) c = _
    rw [nativeFrozenHodgeMatrix_intertwining G g a z₀ hz₀,
      nativeCoefficientMatrixAction_mul,nativeCoefficientMatrixAction_smul]
  have hvar : nativeCoefficientMatrixAction L
      (nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g a z) c) = -u := by
    have h := congrArg (nativeCoefficientMatrixAction L) hASD
    rw [nativeCoefficientMatrixAction_map_add] at h
    have hz : nativeCoefficientMatrixAction L (0 : Fin 6 → W) = 0 := by
      funext i
      simp only [nativeCoefficientMatrixAction,Pi.zero_apply,smul_zero,Finset.sum_const_zero]
    rw [hz] at h
    calc
      _ = (u+nativeCoefficientMatrixAction L
        (nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g a z) c))-u := by abel
      _ = -u := by rw [h]; simp only [zero_sub]
  change u + _ = nativeCoefficientMatrixAction
    (L*((nativeActualChartHodgeMatrix G g a z₀)-
      (nativeActualChartHodgeMatrix G g a z))*B) u
  rw [nativeCoefficientMatrixAction_mul,hBu,nativeCoefficientMatrixAction_mul,
    nativeCoefficientMatrixAction_sub,nativeCoefficientMatrixAction_map_sub]
  simp only [nativeActualChartHodgeMatrix]
  rw [hfixed,hvar]
  abel

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
