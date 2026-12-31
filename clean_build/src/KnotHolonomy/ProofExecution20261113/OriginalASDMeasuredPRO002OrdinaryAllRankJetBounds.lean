import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeFirstNormBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds

universe u

open private matrixLift matrixLift_apply matrixLift_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
open private orderedD coordD next_ordered_coefficients coefficient_compact_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators

/-- The same four ordinary coordinate derivatives, in their given order. -/
def sameOrdinaryWord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) (f : Model 4 → F) : Model 4 → F :=
  word.foldr (fun i h z => fderiv ℝ h z (EuclideanSpace.basisFun (Fin 4) ℝ i)) f

/-- At every original tensor rank and covariant order, the unchanged native
jet has a finite smooth ordinary-coordinate formula. Its bound is uniform
over all smooth input tensors on the given compact ordinary patch. -/
theorem same_actual_ordinary_chart_bounds_every_original_rank_and_jet_order
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (a : ASDGeometry.Complement S.completion) (k : ℕ),
      let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
      let W := fun r : ℕ => EuclideanSpace ℝ
        (TensorHSReadout.Index 4 ASDDomains.coefficientDimension r)
      let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let read := fun T : ASDAdjoint.CovariantTensor S.bundle p =>
        AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric a b T
      ∃ coeff : (j : Fin (k+1)) → (Fin j.val → Fin 4) → Model 4 →
          W p →L[ℝ] W (CovariantSobolev.tensorRank p k),
        (∀ j word, ContDiffOn ℝ ∞ (coeff j word) U) ∧
        (∀ T : actualOriginalNativeSmoothTensors S p, ∀ z ∈ U,
          AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric a b
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T.val T.property k) z =
            ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
              coeff j word z (sameOrdinaryWord (List.ofFn word) (read T.val) z)) ∧
        ∀ (L : Set (Model 4)), IsCompact L → L ⊆ U →
          ∃ C : ℝ, 0 < C ∧ ∀ (T : actualOriginalNativeSmoothTensors S p)
            (z : Model 4), z ∈ L →
            ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
              T.val k ((extChartAt (𝓡 4) a).symm z)‖ ≤
              C * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
                ‖sameOrdinaryWord (List.ofFn word) (read T.val) z‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p a k U W b read
  let d := fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i
  let R := fun j => CovariantSobolev.tensorRank p j
  let tensorAt (T : actualOriginalNativeSmoothTensors S p) (j : ℕ) :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T.val T.property j
  let src (T : actualOriginalNativeSmoothTensors S p) (j : ℕ) :=
    AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric a b (tensorAt T j)
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  have hRead (T : actualOriginalNativeSmoothTensors S p) :
      ContDiffOn ℝ ∞ (read T.val) U :=
    AdjointTensorChartReadout.localReadout_smooth S.bundle S.adjoint
      S.metricData.metric a b T.val T.property
  have hCoefficients : ∀ j : ℕ,
      ∃ coeff : (l : Fin (j+1)) → (Fin l.val → Fin 4) → Model 4 → W p →L[ℝ] W (R j),
        (∀ l word, ContDiffOn ℝ ∞ (coeff l word) U) ∧
        ∀ T : actualOriginalNativeSmoothTensors S p, ∀ z ∈ U,
          src T j z = ∑ l : Fin (j+1), ∑ word : Fin l.val → Fin 4,
            coeff l word z (orderedD d (List.ofFn word) (read T.val) z) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ _ _ => ContinuousLinearMap.id ℝ (W p),?_,?_⟩
      · intro l word
        exact contDiffOn_const
      · intro T z hz
        simp [src,tensorAt,read,AdjointHigherCovariantJets.smoothJetTensor_zero,
          orderedD]
        rfl
    | succ j ih =>
      obtain ⟨coeff,hCoeff,hFormula⟩ := ih
      let A (i : Fin 4) (z : Model 4) : W (R j) →L[ℝ] W (R j + 1) :=
        matrixLift (AdjointTensorLocalOperator.principalMatrix S.completion
          S.metricData.metric a ASDDomains.coefficientDimension (R j) i z)
      let B (z : Model 4) : W (R j) →L[ℝ] W (R j + 1) :=
        matrixLift (AdjointTensorLocalOperator.zeroOrderMatrix S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint a b (R j) z)
      have hA (i : Fin 4) : ContDiffOn ℝ ∞ (A i) U := by
        apply matrixLift_smooth
        exact fun r c => AdjointTensorLocalOperator.principalMatrix_contDiffOn
          S.bundle S.adjoint S.metricData.metric a ASDDomains.coefficientDimension (R j) i r c
      have hB : ContDiffOn ℝ ∞ B U := by
        apply matrixLift_smooth
        exact fun r c => AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn
          S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a b (R j) r c
      obtain ⟨next,hNext,hNextValue⟩ :=
        next_ordered_coefficients d hU j coeff hCoeff A B hA hB
      refine ⟨next,hNext,?_⟩
      intro T z hz
      have hNative : src T (j+1) z =
          (∑ i : Fin 4, A i z (fderiv ℝ (src T j) z (d i))) + B z (src T j z) := by
        let op := AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint a b (R j)
        have hOp : op (src T j) z = src T (j+1) z := by
          change op (src T j) z = AdjointTensorChartReadout.localReadout
            S.bundle S.adjoint S.metricData.metric a b (tensorAt T (j+1)) z
          rw [show tensorAt T (j+1) = _ from AdjointHigherCovariantJets.smoothJetTensor_succ
            S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint T.val T.property j]
          exact AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
            S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a b _
            (tensorAt T j) (AdjointHigherCovariantJets.smoothJetTensor_smooth
              S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint T.val T.property j)
            z hz
        have hOpValue : op (src T j) z =
            (∑ i : Fin 4, A i z (fderiv ℝ (src T j) z (d i))) + B z (src T j z) := by
          dsimp only [op]
          rw [AdjointTensorLocalOperator.tensorOperator_full_value]
          simp only [A,B,d]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro i _
            exact (matrixLift_apply _ _).symm
          · exact (matrixLift_apply _ _).symm
        exact hOp.symm.trans hOpValue
      exact hNative.trans (hNextValue (read T.val) (src T j) (hRead T) (hFormula T) z hz)
  obtain ⟨coeff,hCoeff,hFormula⟩ := hCoefficients k
  refine ⟨coeff,hCoeff,?_,?_⟩
  · intro T z hz
    exact hFormula T z hz
  · intro L hL hLU
    obtain ⟨C,hC,hBound⟩ := coefficient_compact_bound coeff hCoeff L hL hLU
    refine ⟨C,hC,?_⟩
    intro T z hz
    have hNative :
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val k
            ((extChartAt (𝓡 4) a).symm z)‖ = ‖src T k z‖ := by
      rw [same_original_weighted_jet_is_its_same_native_tensor_read S p T.val T.property
        (fun _ => 1) k ((extChartAt (𝓡 4) a).symm z),one_smul]
      exact (AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint
        S.metricData.metric a b ASDDomains.coefficientBasis (tensorAt T k) z (hLU hz)).symm
    rw [hNative,hFormula T z (hLU hz)]
    exact hBound (fun j word => orderedD d (List.ofFn word) (read T.val) z) z hz

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
