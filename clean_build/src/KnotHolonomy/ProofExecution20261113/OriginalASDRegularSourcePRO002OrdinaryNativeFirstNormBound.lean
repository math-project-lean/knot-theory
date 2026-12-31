import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeOrdinaryBodyRead

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeFirstNormBound
universe u

open private matrixLift matrixLift_apply matrixLift_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet

/-- On an actual compact ordinary chart, the same native zero and first jet
norms are bounded by the value and four derivatives of the same anchored read.
Every rank is allowed. This pointwise norm estimate assumes neither native
jet measurability nor a new Sobolev-core admission. -/
theorem same_actual_native_first_jet_norm_is_bounded_by_its_ordinary_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (a : ASDGeometry.Complement S.completion)
      (L : Set (Model 4)), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a →
      ∃ C : ℝ, 0 < C ∧ ∀ (T : actualOriginalNativeSmoothTensors S p)
        (z : Model 4), z ∈ L →
        let θ := AdjointTensorChartReadout.localReadout S.bundle S.adjoint
          S.metricData.metric a (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T.val
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          T.val 0 ((extChartAt (𝓡 4) a).symm z)‖ +
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          T.val 1 ((extChartAt (𝓡 4) a).symm z)‖ ≤
        C * (‖θ z‖ + ∑ j : Fin 4,
          ‖fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p a L hL hLU
  let W (k : ℕ) := EuclideanSpace ℝ
    (TensorHSReadout.Index 4 ASDDomains.coefficientDimension k)
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let A (j : Fin 4) (z : Model 4) : W p →L[ℝ] W (p+1) :=
    matrixLift (AdjointTensorLocalOperator.principalMatrix
      S.completion S.metricData.metric a ASDDomains.coefficientDimension p j z)
  let B (z : Model 4) : W p →L[ℝ] W (p+1) :=
    matrixLift (AdjointTensorLocalOperator.zeroOrderMatrix S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a b p z)
  have hA (j : Fin 4) : ContDiffOn ℝ ∞ (A j) U := by
    apply matrixLift_smooth
    exact fun i k => AdjointTensorLocalOperator.principalMatrix_contDiffOn
      S.bundle S.adjoint S.metricData.metric a ASDDomains.coefficientDimension p j i k
  have hB : ContDiffOn ℝ ∞ B U := by
    apply matrixLift_smooth
    exact fun i k => AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a b p i k
  choose A0 hA0 using fun j : Fin 4 =>
    hL.exists_bound_of_continuousOn ((hA j).continuousOn.mono hLU)
  obtain ⟨B0,hB0⟩ := hL.exists_bound_of_continuousOn (hB.continuousOn.mono hLU)
  let C := 1 + |B0| + ∑ j : Fin 4, |A0 j|
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : |B0| ≤ C := by
    have hs : 0 ≤ ∑ j : Fin 4, |A0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [C]
    linarith
  have hAC (j : Fin 4) : |A0 j| ≤ C := by
    have hs : |A0 j| ≤ ∑ i : Fin 4, |A0 i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (A0 i)) (Finset.mem_univ j)
    dsimp [C]
    linarith [abs_nonneg B0]
  refine ⟨1 + C, by linarith, ?_⟩
  intro T z hz
  let θ := AdjointTensorChartReadout.localReadout S.bundle S.adjoint
    S.metricData.metric a b T.val
  let θ' := AdjointTensorChartReadout.localReadout S.bundle S.adjoint
    S.metricData.metric a b (actualOriginalNativeSmoothFirstJet S p T)
  let d (j : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ j
  have hFormula : θ' z =
      (∑ j : Fin 4, A j z (fderiv ℝ θ z (d j))) + B z (θ z) := by
    have hOp : AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint a b p θ z = θ' z :=
      AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint a b p T.val T.property z (hLU hz)
    rw [AdjointTensorLocalOperator.tensorOperator_full_value] at hOp
    have hARead (j : Fin 4) : A j z (fderiv ℝ θ z (d j)) =
        WithLp.toLp 2 ((AdjointTensorLocalOperator.principalMatrix
          S.completion S.metricData.metric a ASDDomains.coefficientDimension p j z).mulVec
            (fderiv ℝ θ z (d j)).ofLp) :=
      matrixLift_apply _ _
    have hBRead : B z (θ z) = WithLp.toLp 2
        ((AdjointTensorLocalOperator.zeroOrderMatrix S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint a b p z).mulVec (θ z).ofLp) :=
      matrixLift_apply _ _
    rw [hBRead]
    simp_rw [hARead]
    exact hOp.symm
  have hAPoint (j : Fin 4) (w : W p) : ‖A j z w‖ ≤ C * ‖w‖ :=
    (A j z).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right ((hA0 j z hz).trans ((le_abs_self _).trans (hAC j)))
        (norm_nonneg w))
  have hBPoint (w : W p) : ‖B z w‖ ≤ C * ‖w‖ :=
    (B z).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right ((hB0 z hz).trans ((le_abs_self _).trans hBC))
        (norm_nonneg w))
  have hFirst : ‖θ' z‖ ≤ C * (‖θ z‖ + ∑ j : Fin 4, ‖fderiv ℝ θ z (d j)‖) := by
    rw [hFormula]
    calc
      _ ≤ (∑ j : Fin 4, ‖A j z (fderiv ℝ θ z (d j))‖) + ‖B z (θ z)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      _ ≤ (∑ j : Fin 4, C * ‖fderiv ℝ θ z (d j)‖) + C * ‖θ z‖ :=
        add_le_add (Finset.sum_le_sum fun j _ => hAPoint j _) (hBPoint _)
      _ = _ := by rw [← Finset.mul_sum, ← mul_add, add_comm]
  have hZeroNorm :
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val 0
        ((extChartAt (𝓡 4) a).symm z)‖ = ‖θ z‖ := by
    rw [actual_original_native_zero_jet_readout]
    exact (AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint
      S.metricData.metric a b ASDDomains.coefficientBasis T.val z (hLU hz)).symm
  have hFirstNorm :
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val 1
        ((extChartAt (𝓡 4) a).symm z)‖ = ‖θ' z‖ := by
    rw [actual_original_native_first_jet_linear_readout S p T]
    exact (AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint
      S.metricData.metric a b ASDDomains.coefficientBasis
      (actualOriginalNativeSmoothFirstJet S p T) z (hLU hz)).symm
  change _ ≤ (1 + C) * (‖θ z‖ + ∑ j : Fin 4, ‖fderiv ℝ θ z (d j)‖)
  rw [hZeroNorm,hFirstNorm]
  have hs : 0 ≤ ∑ j : Fin 4, ‖fderiv ℝ θ z (d j)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith only [hFirst, hs]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeFirstNormBound
