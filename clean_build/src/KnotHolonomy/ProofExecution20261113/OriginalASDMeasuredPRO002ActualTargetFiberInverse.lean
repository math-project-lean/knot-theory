import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetFiberInverse
universe u
abbrev V := Model 4

/-- Equality of the actual native CFC zero coordinates is faithful on the
whole original tensor at the same physical point. -/
theorem same_original_CFC_point_read_is_faithful_on_every_tensor_rank
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (q : ASDGeometry.Complement S.completion) (p : ℕ),
      Function.Injective (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (p := p)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro q p A B h
  have hInverse := congrArg (pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q p) h
  simpa only [pointTensor_readout] using hInverse

/-- The inverse affine point return is faithful before any averaging. -/
theorem same_actual_cover_point_return_is_faithful
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (p : ℕ), Function.Injective (actualOriginalCoverTensorReturnAt S hGeom s z p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s z p A B h
  let C := S.atlas.charts s
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  apply ContinuousMultilinearMap.ext
  intro v
  have hv := congrArg (fun T => C.fiberIsometry z (T (fun i => e (v i)))) h
  change C.fiberIsometry z ((C.fiberIsometry z).symm
    (A (fun i => e.symm (e (v i))))) =
      C.fiberIsometry z ((C.fiberIsometry z).symm
        (B (fun i => e.symm (e (v i))))) at hv
  simpa only [e.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply] using hv

/-- On the actual original self-dual native fiber, the same signed affine
restoration is inverse to the scalar and three-pair read. In particular the
input two-tensor is proved alternating from native membership; no six-slot
surrogate is substituted for its sixteen ordered native entries. -/
theorem same_native_selfdual_rows_are_recovered_by_their_actual_affine_target_read
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : V ≃L[ℝ] V),
      let C := S.atlas.charts s
      let q := ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
        (L (EuclideanSpace.single i (1 : ℝ)))
      let epsilon := if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1
      let g := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
      g.PosDef → (actualSignedTargetCrossBlock g epsilon).det ≠ 0 →
    ∀ (theta0 : ScalarTensor) (theta2 : TwoTensor),
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 theta2) ∈ nativeSelfDualValues S q →
      let v := actualScalarTargetEncode theta0 + actualAffineTwoTargetEncode L theta2
      let restored := actualSignedTargetRestore g epsilon v
      actualTargetAffineScalar L restored = theta0 ∧
        actualTargetAffineTwo L restored = theta2 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s z L C q gc dir epsilon g hPos hDet theta0 theta2 hNative v restored
  obtain ⟨F,hF,hRead⟩ := hNative
  have hFValue : ASDGeometry.hodgeAt S.completion S.metricData.metric q F = F := by
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q F - F = 0 at hF
    exact sub_eq_zero.mp hF
  have hReturn : actualOriginalCoverTensorReturnAt S hGeom s z 2 theta2 =
      F.toContinuousMultilinearMap := by
    apply same_original_CFC_point_read_is_faithful_on_every_tensor_rank S q 2
    exact hRead.symm
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  let A : V [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointModel :=
    (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      (F.compContinuousLinearMap e.toContinuousLinearMap)
  have hTheta : theta2 = A.toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro w
    have h := congrArg (fun T => C.fiberIsometry z (T (fun i => e (w i)))) hReturn
    change C.fiberIsometry z ((C.fiberIsometry z).symm
      (theta2 (fun i => e.symm (e (w i))))) = A w at h
    simpa only [e.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using h
  let y : TargetFull := WithLp.toLp 2
    (actualTargetColor (theta0 Fin.elim0),
      WithLp.toLp 2 (fun a : Fin 3 × Fin 6 =>
        (actualTargetColor (theta2
          ![L (EuclideanSpace.single (ASDGeometry.pairFirst a.2) (1 : ℝ)),
            L (EuclideanSpace.single (ASDGeometry.pairSecond a.2) (1 : ℝ))])).ofLp a.1))
  have hPair (l : Fin 6) : actualTargetColumn l y = actualTargetColor
      (theta2 ![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
        L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))]) := by
    apply PiLp.ext
    intro a
    rfl
  have hFPair (l : Fin 6) : actualTargetColor
      (C.fiberIsometry z (F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
        actualTargetColumn l y := by
    rw [hPair,hTheta]
    change actualTargetColor (C.fiberIsometry z
      (F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
      actualTargetColor (C.fiberIsometry z (F (fun i => e
        (![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i))))
    have hArgs : (fun i : Fin 2 => e
        (![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i)) =
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hScalar : actualTargetAffineScalar L y = theta0 := by
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    rw [hw]
    apply actualTargetColor.injective
    exact (same_actual_affine_target_restoration_has_the_original_pair_values L y).1
  have hTwo : actualTargetAffineTwo L y = theta2 := by
    let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L.toLinearEquiv
    have hBasis (i : Fin 4) : basis i = L (EuclideanSpace.single i (1 : ℝ)) := by
      change L (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
      rw [EuclideanSpace.basisFun_apply]
    have hAlt : (actualTargetTwoAlt y).compContinuousLinearMap L.symm.toContinuousLinearMap = A := by
      apply same_six_actual_basis_pairs_determine_the_alternating_tensor basis
      intro l
      simp only [hBasis]
      apply actualTargetColor.injective
      change actualTargetColor (actualTargetAffineTwo L y
        ![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))]) = _
      rw [(same_actual_affine_target_restoration_has_the_original_pair_values L y).2,hPair,hTheta]
      rfl
    rw [hTheta]
    exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hAlt
  have hSelf : ActualSignedSelfDual g epsilon y := by
    intro a
    funext l
    have hHodge := same_original_hodge_has_its_actual_affine_cover_row S hGeom s z L F l
    rw [hFValue] at hHodge
    change F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
      epsilon • ∑ j : Fin 6,
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j •
          F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] at hHodge
    have h := congrArg (fun w => actualTargetColor (C.fiberIsometry z w)) hHodge
    simp only [map_smul,map_sum] at h
    have hPairSum :
        (∑ j : Fin 6,FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j •
          actualTargetColor (C.fiberIsometry z
            (F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)]))) =
        ∑ j : Fin 6,FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j •
          actualTargetColumn j y := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg
        (FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j • ·) (hFPair j)
    rw [hFPair l,hPairSum] at h
    have ha := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w.ofLp a) h
    simp only [PiLp.smul_apply,euclidean_sum_apply,actualTargetColumn_value,smul_eq_mul] at ha
    simpa only [actualSignedHodge,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc] using ha.symm
  have hSquare := same_actual_affine_cover_signed_hodge_is_an_involution S hGeom s z L
  have hInverse := (same_signed_target_has_its_exact_smooth_twelve_encode_restore
    (Set.univ : Set V) ∅ (fun _ : V => g) epsilon contDiffOn_const
    (fun _ _ => hPos) (fun _ _ => hDet) isCompact_empty (empty_subset _)).2.2.2
      (0 : V) (Set.mem_univ _) hSquare
  have hInput : v = actualSignedTargetEncode y := by
    dsimp only [v]
    rw [←hScalar,←hTwo]
    exact same_actual_affine_target_read_encodes_its_literal_restored_rows L y
  have hRestored : restored = y := by
    change actualSignedTargetRestore g epsilon v = y
    rw [hInput]
    exact hInverse.2 y hSelf
  rw [hRestored]
  exact ⟨hScalar,hTwo⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetFiberInverse
