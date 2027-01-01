import KnotHolonomy.ContractRevision20261020.NativeActualChartHodgeGain
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge

/-! Actual full normal-cover specialization; all geometry is derived from the unchanged original setup. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
  ENNReal SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeFourierRegularity NativeMetricCoordinates
open NativeNormalCoverMetricGram NativeNormalCoverHodge NativeNormalCoverSignedDensity
open NativeNormalFullCoverOrientation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (setup : ASDSetup.Raw.{u} d nu omega) (hsetup : setup.GeometryConditions)

def nativeNormalCoverGram (s : Completion.Surface d) (z : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  actualCoverMetricGram nu (setup.metricData.surfaceMetrics s)
    (setup.metricData.normalConnections s) z

theorem nativeNormalCoverGram_posDef (s : Completion.Surface d) (z : Model 4) :
    (nativeNormalCoverGram setup s z).PosDef :=
  actualCoverMetricGram_posDef nu (setup.metricData.surfaceMetrics s)
    (setup.metricData.normalConnections s) z

/-- The SAME original coefficient function, with its finite matrix type
retained explicitly for matrix multiplication. -/
def nativeActualNormalHodgeMatrix (s : Completion.Surface d) (z : Model 4) :
    Matrix (Fin 6) (Fin 6) ℝ := actualNormalCoverHodgeCoefficient setup s z

def nativeNormalFrozenFrameMatrix (s : Completion.Surface d) (z₀ : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ := (CFC.sqrt (nativeNormalCoverGram setup s z₀))⁻¹

def nativeNormalFrozenFrameInverse (s : Completion.Surface d) (z₀ : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ := CFC.sqrt (nativeNormalCoverGram setup s z₀)

theorem nativeNormalMetricSqrt_posDef (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) :
    (CFC.sqrt (nativeNormalCoverGram setup s z₀)).PosDef := by
  have hM := nativeNormalCoverGram_posDef setup s z₀
  have hs : (CFC.sqrt (nativeNormalCoverGram setup s z₀)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact hs.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff _ hM.posSemidef.nonneg).mpr hM.isUnit)

theorem nativeNormalFrozenFrame_matrix_inverse (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) :
    nativeNormalFrozenFrameMatrix setup s z₀ * nativeNormalFrozenFrameInverse setup s z₀ = 1 ∧
    nativeNormalFrozenFrameInverse setup s z₀ * nativeNormalFrozenFrameMatrix setup s z₀ = 1 := by
  have hu : IsUnit (CFC.sqrt (nativeNormalCoverGram setup s z₀)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (nativeNormalMetricSqrt_posDef setup s z₀ hz₀).isUnit
  exact ⟨Matrix.nonsing_inv_mul _ hu,Matrix.mul_nonsing_inv _ hu⟩

theorem nativeNormalMetric_inverse_frozenFrame (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) :
    (nativeNormalCoverGram setup s z₀)⁻¹ =
      nativeNormalFrozenFrameMatrix setup s z₀ * (nativeNormalFrozenFrameMatrix setup s z₀)ᵀ := by
  let S := CFC.sqrt (nativeNormalCoverGram setup s z₀)
  have hp : S.PosDef := nativeNormalMetricSqrt_posDef setup s z₀ hz₀
  have hs : Sᵀ = S := hp.isHermitian.isSymm
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hsq : S*S = nativeNormalCoverGram setup s z₀ :=
    CFC.sqrt_mul_sqrt_self _ (nativeNormalCoverGram_posDef setup s z₀).posSemidef.nonneg
  change (nativeNormalCoverGram setup s z₀)⁻¹ = S⁻¹*(S⁻¹)ᵀ
  rw [Matrix.transpose_nonsing_inv,hs]
  apply Matrix.inv_eq_left_inv
  calc
    (S⁻¹*S⁻¹)*nativeNormalCoverGram setup s z₀ = (S⁻¹*S⁻¹)*(S*S) := by rw [hsq]
    _ = S⁻¹*((S⁻¹*S)*S) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul S hu,Matrix.one_mul,Matrix.nonsing_inv_mul S hu]

theorem nativeNormalDensity_frozenFrame_det (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) :
    actualNormalCoverSignedDensity setup s z₀ * (nativeNormalFrozenFrameMatrix setup s z₀).det =
      actualNormalFullCoverOrientationSign setup.completion nu (setup.atlas.charts s).chart z₀ := by
  let S := CFC.sqrt (nativeNormalCoverGram setup s z₀)
  have hp : S.PosDef := nativeNormalMetricSqrt_posDef setup s z₀ hz₀
  have hsq : S*S = nativeNormalCoverGram setup s z₀ :=
    CFC.sqrt_mul_sqrt_self _ (nativeNormalCoverGram_posDef setup s z₀).posSemidef.nonneg
  have hdet : (nativeNormalCoverGram setup s z₀).det = S.det^2 := by
    rw [← hsq,Matrix.det_mul,pow_two]
  have hroot : Real.sqrt (nativeNormalCoverGram setup s z₀).det = S.det := by
    rw [hdet,Real.sqrt_sq hp.det_pos.le]
  change (actualNormalFullCoverOrientationSign setup.completion nu (setup.atlas.charts s).chart z₀ *
    Real.sqrt (nativeNormalCoverGram setup s z₀).det) * (S⁻¹).det = _
  rw [hroot,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,mul_assoc,
    mul_inv_cancel₀ hp.det_pos.ne',mul_one]

theorem nativeNormalHodgeCoefficient_action (s : Completion.Surface d) (z : Model 4)
    (u : Fin 6 → ℝ) :
    nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient setup s z) u =
      fun k => actualNormalCoverSignedDensity setup s z • actualTwoFormCoefficientHodge
        (actualTwoFormCoefficientPullback (nativeNormalCoverGram setup s z)⁻¹ u) k := by
  funext k
  simp only [nativeCoefficientMatrixAction,actualNormalCoverHodgeCoefficient,
    actualTwoFormCoefficientHodge,actualTwoFormCoefficientPullback,nativeNormalCoverGram,
    Finset.smul_sum,mul_smul]

/-- At the frozen original metric point, its original Hodge matrix is
exactly the signed complementary-pair operator in the actual constant
inverse-Gram frame. -/
theorem nativeNormalFrozenHodgeMatrix_intertwining (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) :
    nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀) *
        (nativeActualNormalHodgeMatrix setup s z₀) =
      (actualNormalFullCoverOrientationSign setup.completion nu (setup.atlas.charts s).chart z₀ •
        nativeHodgePairMatrix) * nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀) := by
  apply nativeCoefficientMatrixAction_ext
  intro u
  rw [nativeCoefficientMatrixAction_mul,nativeActualNormalHodgeMatrix,nativeNormalHodgeCoefficient_action,
    nativeCoefficientMatrixAction_mul,nativeCoefficientMatrixAction_smul,
    nativeHodgePairMatrix_action]
  change actualTwoFormCoefficientPullback (nativeNormalFrozenFrameMatrix setup s z₀)
      (fun k => actualNormalCoverSignedDensity setup s z₀ • actualTwoFormCoefficientHodge
        (actualTwoFormCoefficientPullback (nativeNormalCoverGram setup s z₀)⁻¹ u) k) = _
  rw [actualTwoFormCoefficientPullback_smul,nativeNormalMetric_inverse_frozenFrame setup s z₀ hz₀,
    actualTwoFormCoefficientPullback_hodge_inverseGram]
  funext k
  simp only [Pi.smul_apply,smul_smul,nativeNormalDensity_frozenFrame_det setup s z₀ hz₀]
  rfl

def nativeNormalFrozenHodgeDefectMatrix (s : Completion.Surface d) (z₀ z : Model 4) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀) *
    ((nativeActualNormalHodgeMatrix setup s z₀)-
      (nativeActualNormalHodgeMatrix setup s z)) *
      nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse setup s z₀)

theorem nativeNormalFrozenHodgeDefectMatrix_self (s : Completion.Surface d) (z₀ : Model 4) :
    nativeNormalFrozenHodgeDefectMatrix setup s z₀ z₀ = 0 := by
  simp only [nativeNormalFrozenHodgeDefectMatrix,sub_self,Matrix.mul_zero,Matrix.zero_mul]

include hsetup in
theorem nativeNormalFrozenHodgeDefectMatrix_contDiffOn (s : Completion.Surface d)
    (z₀ : Model 4) (i j : Fin 6) :
    ContDiffOn ℝ ∞ (fun z => nativeNormalFrozenHodgeDefectMatrix setup s z₀ z i j)
      (ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) := by
  simp only [nativeNormalFrozenHodgeDefectMatrix,Matrix.mul_apply,Matrix.sub_apply,
    nativeActualNormalHodgeMatrix]
  apply ContDiffOn.sum
  intro k hk
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro l hl
  exact contDiffOn_const.mul (contDiffOn_const.sub
    (actualNormalCoverHodgeCoefficient_contDiffOn setup hsetup s l k))

/-- The exact variable defect equation for the SAME coefficient family
after the ONE fixed actual inverse-Gram frame change. -/
theorem nativeNormalFrozenHodgeDefectMatrix_equation
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Completion.Surface d) (z₀ z : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) (c : Fin 6 → W)
    (hASD : c + nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient setup s z) c = 0) :
    let u := nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀)) c
    u + actualNormalFullCoverOrientationSign setup.completion nu (setup.atlas.charts s).chart z₀ •
      nativeCoefficientMatrixAction nativeHodgePairMatrix u =
        nativeCoefficientMatrixAction (nativeNormalFrozenHodgeDefectMatrix setup s z₀ z) u := by
  let L := nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀)
  let B := nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse setup s z₀)
  let u := nativeCoefficientMatrixAction L c
  have hBL : B*L = 1 := nativeExteriorTwoMatrix_inverse _ _
    (nativeNormalFrozenFrame_matrix_inverse setup s z₀ hz₀).1
  have hBu : nativeCoefficientMatrixAction B u = c := by
    rw [← nativeCoefficientMatrixAction_mul,hBL,nativeCoefficientMatrixAction_one]
  have hfixed : nativeCoefficientMatrixAction L
      (nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient setup s z₀) c) =
      actualNormalFullCoverOrientationSign setup.completion nu (setup.atlas.charts s).chart z₀ •
        nativeCoefficientMatrixAction nativeHodgePairMatrix u := by
    rw [← nativeCoefficientMatrixAction_mul]
    change nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀) *
        (nativeActualNormalHodgeMatrix setup s z₀)) c = _
    rw [nativeNormalFrozenHodgeMatrix_intertwining setup s z₀ hz₀,
      nativeCoefficientMatrixAction_mul,nativeCoefficientMatrixAction_smul]
  have hvar : nativeCoefficientMatrixAction L
      (nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient setup s z) c) = -u := by
    have h := congrArg (nativeCoefficientMatrixAction L) hASD
    rw [nativeCoefficientMatrixAction_map_add] at h
    have hz : nativeCoefficientMatrixAction L (0 : Fin 6 → W) = 0 := by
      funext i
      simp only [nativeCoefficientMatrixAction,Pi.zero_apply,smul_zero,Finset.sum_const_zero]
    rw [hz] at h
    calc
      _ = (u+nativeCoefficientMatrixAction L
        (nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient setup s z) c))-u := by abel
      _ = -u := by rw [h]; simp only [zero_sub]
  change u + _ = nativeCoefficientMatrixAction
    (L*((nativeActualNormalHodgeMatrix setup s z₀)-
      (nativeActualNormalHodgeMatrix setup s z))*B) u
  rw [nativeCoefficientMatrixAction_mul,hBu,nativeCoefficientMatrixAction_mul,
    nativeCoefficientMatrixAction_sub,nativeCoefficientMatrixAction_map_sub]
  simp only [nativeActualNormalHodgeMatrix]
  rw [hfixed,hvar]
  abel

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
