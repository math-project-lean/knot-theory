import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDRegularSourcePRO002HigherVanishingJets
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameNativePhysicalRepresentative

universe u
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

/-- Every given original native vector has a physical representative with
exactly its original CFC zero value. The original pointwise CFC inverse is
used at the same physical point; no source or frame is replaced. -/
theorem same_original_native_vector_has_its_literal_physical_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (φ : P → ℝ)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      ∃ T : ASDAdjoint.CovariantTensor S.bundle p,
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k φ x T ∧
        ∀ q : P, CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q) =
            φ q • (x : ASDDomains.JetSpace S.measure p k) 0 q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro p k φ x
  let T : ASDAdjoint.CovariantTensor S.bundle p := fun q =>
    pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q p
      (φ q • (x : ASDDomains.JetSpace S.measure p k) 0 q)
  have hRead (q : P) : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T q) =
        φ q • (x : ASDDomains.JetSpace S.measure p k) 0 q :=
    readout_pointTensor S.bundle S.adjoint S.metricData.metric q p _
  refine ⟨T,?_,hRead⟩
  unfold ASDDomains.PhysicalRealization
  apply Filter.Eventually.of_forall
  intro q
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T q =
      φ q • (x : ASDDomains.JetSpace S.measure p k) 0 q
  apply PiLp.ext
  intro idx
  have hi := congrArg
    (fun z : CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) p 0 => z idx) (hRead q)
  simpa [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout,
    CovariantSobolev.tensorRank] using hi

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameNativePhysicalRepresentative

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryGivenCoordinateBounds

universe u v

open private matrixLift matrixLift_apply matrixLift_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
open private orderedD coordD next_ordered_coefficients coefficient_compact_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators

/-- A prescribed smooth coordinate factor is propagated through the original
covariant jet operators. This uses the same native tensors and permits the
actual Hom, affine and scalar factors to be supplied at the initial slot. -/
theorem same_given_smooth_coordinates_bound_all_original_native_jets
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
      ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (M : Model 4 → F →L[ℝ] W p), ContDiffOn ℝ ∞ M U →
      ∃ coeff : (j : Fin (k+1)) → (Fin j.val → Fin 4) → Model 4 →
          F →L[ℝ] W (CovariantSobolev.tensorRank p k),
        (∀ j word, ContDiffOn ℝ ∞ (coeff j word) U) ∧
        (∀ T : actualOriginalNativeSmoothTensors S p, ∀ f : Model 4 → F,
          ContDiffOn ℝ ∞ f U → (∀ z ∈ U, read T.val z = M z (f z)) →
          ∀ z ∈ U,
          AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric a b
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T.val T.property k) z =
            ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
              coeff j word z (sameOrdinaryWord (List.ofFn word) f z)) ∧
        ∀ (L : Set (Model 4)), IsCompact L → L ⊆ U →
          ∃ C : ℝ, 0 < C ∧ ∀ (T : actualOriginalNativeSmoothTensors S p)
            (f : Model 4 → F), ContDiffOn ℝ ∞ f U →
            (∀ z ∈ U, read T.val z = M z (f z)) →
            ∀ (z : Model 4), z ∈ L →
            ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
              T.val k ((extChartAt (𝓡 4) a).symm z)‖ ≤
              C * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
                ‖sameOrdinaryWord (List.ofFn word) f z‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p a k U W b read F _ _ M hM
  let d := fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i
  let R := fun j => CovariantSobolev.tensorRank p j
  let tensorAt (T : actualOriginalNativeSmoothTensors S p) (j : ℕ) :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T.val T.property j
  let src (T : actualOriginalNativeSmoothTensors S p) (j : ℕ) :=
    AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric a b (tensorAt T j)
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  have hCoefficients : ∀ j : ℕ,
      ∃ coeff : (l : Fin (j+1)) → (Fin l.val → Fin 4) → Model 4 → F →L[ℝ] W (R j),
        (∀ l word, ContDiffOn ℝ ∞ (coeff l word) U) ∧
        ∀ T : actualOriginalNativeSmoothTensors S p, ∀ f : Model 4 → F,
          ContDiffOn ℝ ∞ f U → (∀ z ∈ U, read T.val z = M z (f z)) →
          ∀ z ∈ U,
          src T j z = ∑ l : Fin (j+1), ∑ word : Fin l.val → Fin 4,
            coeff l word z (orderedD d (List.ofFn word) f z) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ _ z => M z,?_,?_⟩
      · intro l word
        exact hM
      · intro T f hf hRead z hz
        have hSum :
            (∑ l : Fin (0+1), ∑ word : Fin l.val → Fin 4,
              M z (orderedD d (List.ofFn word) f z)) = M z (f z) := by
          letI : Subsingleton (Fin (0+1)) := Fin.subsingleton_one
          rw [Fintype.sum_subsingleton _ (0 : Fin (0+1))]
          change (∑ word : Fin 0 → Fin 4,
            M z (orderedD d (List.ofFn word) f z)) = M z (f z)
          rw [Fintype.sum_subsingleton _ (fun i : Fin 0 => Fin.elim0 i)]
          rfl
        change src T 0 z = ∑ l : Fin (0+1), ∑ word : Fin l.val → Fin 4,
          M z (orderedD d (List.ofFn word) f z)
        rw [hSum]
        simpa only [src,tensorAt,read,AdjointHigherCovariantJets.smoothJetTensor_zero,
          CovariantSobolev.tensorRank,Nat.zero_add,Nat.add_zero] using hRead z hz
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
      intro T f hf hRead z hz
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
      exact hNative.trans (hNextValue f (src T j) hf (hFormula T f hf hRead) z hz)
  obtain ⟨coeff,hCoeff,hFormula⟩ := hCoefficients k
  refine ⟨coeff,hCoeff,?_,?_⟩
  · intro T f hf hRead z hz
    exact hFormula T f hf hRead z hz
  · intro L hL hLU
    obtain ⟨C,hC,hBound⟩ := coefficient_compact_bound coeff hCoeff L hL hLU
    refine ⟨C,hC,?_⟩
    intro T f hf hRead z hz
    have hNative :
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val k
            ((extChartAt (𝓡 4) a).symm z)‖ = ‖src T k z‖ := by
      rw [same_original_weighted_jet_is_its_same_native_tensor_read S p T.val T.property
        (fun _ => 1) k ((extChartAt (𝓡 4) a).symm z),one_smul]
      exact (AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint
        S.metricData.metric a b ASDDomains.coefficientBasis (tensorAt T k) z (hLU hz)).symm
    rw [hNative,hFormula T f hf hRead z (hLU hz)]
    exact hBound (fun j word => orderedD d (List.ofFn word) f z) z hz


end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryGivenCoordinateBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryUniformCoreBounds

universe u v

open private jet_sum_mono from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

/-- The original compact chart comparison works with the actual restricted
flat measure; no extension of the coordinate representative is required. -/
theorem same_actual_compact_chart_integrates_every_measurable_native_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (a : P) (L : Set (Model 4)), IsCompact L →
      L ⊆ (extChartAt (𝓡 4) a).target →
    let e := extChartAt (𝓡 4) a
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ (N : P → ℝ), AEStronglyMeasurable N S.measure → Function.support N ⊆ V →
      ∀ (f : Model 4 → ℝ), AEStronglyMeasurable f flat →
      ∀ C : ℝ, (∀ q ∈ V, ‖N q‖ ≤ C * ‖f (e q)‖) →
      eLpNorm N 2 S.measure ≤ (M * ENNReal.ofReal C) * eLpNorm f 2 flat := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro a L hL hLt e V flat
  have hV : MeasurableSet V := by
    have hEq : V = e.symm '' L := by
      ext q
      constructor
      · intro h
        exact ⟨e q,h.2,e.left_inv h.1⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨e.map_target (hLt hz),?_⟩
        simpa only [Set.mem_preimage,e.right_inv (hLt hz)] using hz
    rw [hEq]
    exact (hL.image_of_continuousOn
      ((continuousOn_extChartAt_symm a).mono hLt)).isClosed.measurableSet
  let μL := PhysicalChartL2Comparison.chartWeighted S.completion S.metricData.metric a L
  have hmap : Measure.map e (S.measure.restrict V) = μL :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact
      S.metricData.metric a S.measure hGeom.volume L hL hLt
  have he : AEMeasurable e (S.measure.restrict V) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono Set.inter_subset_left le_rfl)
  obtain ⟨lo,hi,_hlo,_hhi,_hDensity,_hLower,hUpper⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds S.metricData.metric a L hL hLt
  let M : ℝ≥0∞ := ENNReal.ofReal hi ^ (1 / (2 : ℝ≥0∞)).toReal
  refine ⟨M, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top, ?_⟩
  intro N hN hNL f hf C hBound
  have hfμ : AEStronglyMeasurable f μL :=
    (hf.smul_measure (ENNReal.ofReal hi)).mono_measure hUpper
  have hRestrict : eLpNorm N 2 S.measure = eLpNorm N 2 (S.measure.restrict V) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hV, Set.indicator_eq_self.mpr hNL]
  have hPoint : ∀ᵐ q ∂S.measure.restrict V, ‖N q‖ ≤ C * ‖(f ∘ e) q‖ :=
    (ae_restrict_mem hV).mono fun q hq => hBound q hq
  have hMapNorm : eLpNorm (f ∘ e) 2 (S.measure.restrict V) = eLpNorm f 2 μL := by
    rw [← hmap] at hfμ ⊢
    exact (eLpNorm_map_measure hfμ he).symm
  have hCoordinate : eLpNorm f 2 μL ≤ M * eLpNorm f 2 flat :=
    eLpNorm_le_of_measure_le_smul hUpper
  calc
    _ = eLpNorm N 2 (S.measure.restrict V) := hRestrict
    _ ≤ ENNReal.ofReal C * eLpNorm (f ∘ e) 2 (S.measure.restrict V) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hN.mono_measure Measure.restrict_le_self) hPoint 2
    _ = ENNReal.ofReal C * eLpNorm f 2 μL := by rw [hMapNorm]
    _ ≤ ENNReal.ofReal C * (M * eLpNorm f 2 flat) := mul_le_mul_right hCoordinate _
    _ = _ := by rw [← mul_assoc, mul_comm (ENNReal.ofReal C) M]

theorem same_ordinary_ordered_reads_are_smooth_on_the_actual_open_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → F)
    (hf : ContDiffOn ℝ ∞ f U) (word : List (Fin 4)) :
    ContDiffOn ℝ ∞ (sameOrdinaryWord word f) U := by
  induction word with
  | nil => exact hf
  | cons i word ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- The actual selected frames admit each compact ordinary tensor in the
unchanged native core. One finite constant controls every literal native
slot by its actual ordered coordinate reads, at every rank and order. -/
theorem actual_source_frames_supply_uniform_ordinary_native_core_bounds
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (anchor : ASDGeometry.Complement S.completion)
      (L : Set (Model 4)), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    let read := fun T : ASDAdjoint.CovariantTensor S.bundle p =>
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T
    ∃ N : ENNReal, N ≠ ⊤ ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        (∀ q ∉ V, T q = 0) →
        ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
          a.val.val = T ∧
          ∀ l : Fin (k+1),
            eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val l.val)
              2 S.measure ≤
            N * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
              eLpNorm (sameOrdinaryWord (List.ofFn word) (read T)) 2 flat := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k anchor L hL hLU e V flat read
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint anchor
  have hLt : L ⊆ e.target := fun z hz => (hLU hz).1
  have hVEq : V = e.symm '' L := by
    ext q
    constructor
    · intro h
      exact ⟨e q,h.2,e.left_inv h.1⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map_target (hLt hz),?_⟩
      simpa only [Set.mem_preimage,e.right_inv (hLt hz)] using hz
  have hV : IsCompact V := by
    rw [hVEq]
    exact hL.image_of_continuousOn ((continuousOn_extChartAt_symm anchor).mono hLt)
  obtain ⟨M,hM,hIntegral⟩ :=
    same_actual_compact_chart_integrates_every_measurable_native_norm S hGeom anchor L hL hLt
  let witness (j : Fin (k+1)) :=
    (Classical.choose_spec
      (same_actual_ordinary_chart_bounds_every_original_rank_and_jet_order S p anchor j.val)).2.2
        L hL hLU
  let D (j : Fin (k+1)) : ℝ := Classical.choose (witness j)
  have hD (j : Fin (k+1)) : 0 < D j := (Classical.choose_spec (witness j)).1
  let Dall : ℝ := ∑ j : Fin (k+1), D j
  have hDall : 0 < Dall := Finset.sum_pos (fun j _ => hD j) Finset.univ_nonempty
  have hDle (j : Fin (k+1)) : D j ≤ Dall :=
    Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ j)
  let N := M * ENNReal.ofReal Dall
  refine ⟨N,ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top,?_⟩
  intro T hT hZero
  obtain ⟨a,ha⟩ := actual_source_frames_return_every_same_compact_smooth_native_tensor
    S hFrame hGeom hν p k T hT V hV hZero
  refine ⟨a,ha,?_⟩
  intro l
  let J := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l.val
  let f := fun z => ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
    ‖sameOrdinaryWord (List.ofFn word) (read T) z‖
  have hRead : ContDiffOn ℝ ∞ (read T) U :=
    AdjointTensorChartReadout.localReadout_smooth S.bundle S.adjoint S.metricData.metric anchor
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T hT
  have hWord (word : List (Fin 4)) : ContDiffOn ℝ ∞ (sameOrdinaryWord word (read T)) U :=
    same_ordinary_ordered_reads_are_smooth_on_the_actual_open_chart U hU (read T) hRead word
  have hfCont : ContinuousOn f L := by
    apply continuousOn_finset_sum
    intro j _
    apply continuousOn_finset_sum
    intro word _
    exact ((hWord (List.ofFn word)).continuousOn.mono hLU).norm
  have hf : AEStronglyMeasurable f flat := hfCont.aestronglyMeasurable hL.measurableSet
  have hJ : AEStronglyMeasurable J S.measure :=
    (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame (fun _ => 1)
      measurable_const p l.val T hT).aestronglyMeasurable
  have hJSupport : Function.support (fun q => ‖J q‖) ⊆ V := by
    intro q hq
    by_contra hqV
    have hz := actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      T V hV.isClosed hZero l.val q hqV
    exact hq (by change ‖J q‖ = 0; rw [show J q = 0 from hz,norm_zero])
  have hPoint : ∀ q ∈ V, ‖‖J q‖‖ ≤ Dall * ‖f (e q)‖ := by
    intro q hq
    have hActual := (Classical.choose_spec (witness l)).2 ⟨T,hT⟩ (e q) hq.2
    rw [e.left_inv hq.1] at hActual
    have hSums := jet_sum_mono (Nat.le_of_lt_succ l.isLt)
      (fun j word => ‖sameOrdinaryWord (List.ofFn word) (read T) (e q)‖)
      (fun _ _ => norm_nonneg _)
    have hBound := hActual.trans (mul_le_mul (hDle l) hSums
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hDall.le)
    have hNonneg : 0 ≤ f (e q) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    change ‖J q‖ ≤ Dall * f (e q) at hBound
    simpa only [norm_norm,Real.norm_of_nonneg hNonneg] using hBound
  have hIntegralBound := hIntegral (fun q => ‖J q‖) hJ.norm hJSupport f hf Dall hPoint
  rw [eLpNorm_norm _ hJ] at hIntegralBound
  have hSum : eLpNorm f 2 flat ≤ ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
      eLpNorm (sameOrdinaryWord (List.ofFn word) (read T)) 2 flat := by
    have hOuter := eLpNorm_sum_le (μ := flat) (p := (2 : ℝ≥0∞))
      (f := fun j : Fin (k+1) => fun z => ∑ word : Fin j.val → Fin 4,
        ‖sameOrdinaryWord (List.ofFn word) (read T) z‖) (s := Finset.univ) (by norm_num)
    have hOuterFun :
        (∑ j : Fin (k+1), fun z => ∑ word : Fin j.val → Fin 4,
          ‖sameOrdinaryWord (List.ofFn word) (read T) z‖) = f := by
      funext z
      simp only [Finset.sum_apply, f]
    rw [hOuterFun] at hOuter
    refine hOuter.trans (Finset.sum_le_sum fun j _ => ?_)
    have hInner := eLpNorm_sum_le (μ := flat) (p := (2 : ℝ≥0∞))
      (f := fun word : Fin j.val → Fin 4 => fun z =>
        ‖sameOrdinaryWord (List.ofFn word) (read T) z‖) (s := Finset.univ) (by norm_num)
    have hInnerFun :
        (∑ word : Fin j.val → Fin 4, fun z =>
          ‖sameOrdinaryWord (List.ofFn word) (read T) z‖) =
        (fun z => ∑ word : Fin j.val → Fin 4,
          ‖sameOrdinaryWord (List.ofFn word) (read T) z‖) := by
      funext z
      simp only [Finset.sum_apply]
    rw [hInnerFun] at hInner
    refine hInner.trans (Finset.sum_le_sum fun word _ => ?_)
    rw [eLpNorm_norm _ (((hWord (List.ofFn word)).continuousOn.mono hLU).aestronglyMeasurable
      hL.measurableSet)]
  rw [ha]
  exact hIntegralBound.trans (mul_le_mul_right hSum N)


/-- The original native norm is controlled directly by the given smooth
physical coordinates, with the actual smooth coefficient factor retained.
No separate transformed coordinate-jet limit is assumed. -/
theorem actual_source_frames_supply_uniform_native_core_bounds_from_given_smooth_coordinates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (anchor : ASDGeometry.Complement S.completion)
      (L : Set (Model 4)), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    let read := fun T : ASDAdjoint.CovariantTensor S.bundle p =>
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T
    ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (C0 : Model 4 → F →L[ℝ] EuclideanSpace ℝ
        (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p)),
      ContDiffOn ℝ ∞ C0 (AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor) →
    ∃ N : ENNReal, N ≠ ⊤ ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        (∀ q ∉ V, T q = 0) →
        ∀ (fCoord : Model 4 → F),
          ContDiffOn ℝ ∞ fCoord (AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor) →
          (∀ z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor,
            read T z = C0 z (fCoord z)) →
        ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
          a.val.val = T ∧
          ∀ l : Fin (k+1),
            eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val l.val)
              2 S.measure ≤
            N * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
              eLpNorm (sameOrdinaryWord (List.ofFn word) fCoord) 2 flat := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k anchor L hL hLU e V flat read F _ _ C0 hC0
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint anchor
  have hLt : L ⊆ e.target := fun z hz => (hLU hz).1
  have hVEq : V = e.symm '' L := by
    ext q
    constructor
    · intro h
      exact ⟨e q,h.2,e.left_inv h.1⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map_target (hLt hz),?_⟩
      simpa only [Set.mem_preimage,e.right_inv (hLt hz)] using hz
  have hV : IsCompact V := by
    rw [hVEq]
    exact hL.image_of_continuousOn ((continuousOn_extChartAt_symm anchor).mono hLt)
  obtain ⟨M,hM,hIntegral⟩ :=
    same_actual_compact_chart_integrates_every_measurable_native_norm S hGeom anchor L hL hLt
  let witness (j : Fin (k+1)) :=
    (Classical.choose_spec
      (OriginalASDMeasuredPRO002OrdinaryGivenCoordinateBounds.same_given_smooth_coordinates_bound_all_original_native_jets
        S p anchor j.val F C0 hC0)).2.2
        L hL hLU
  let D (j : Fin (k+1)) : ℝ := Classical.choose (witness j)
  have hD (j : Fin (k+1)) : 0 < D j := (Classical.choose_spec (witness j)).1
  let Dall : ℝ := ∑ j : Fin (k+1), D j
  have hDall : 0 < Dall := Finset.sum_pos (fun j _ => hD j) Finset.univ_nonempty
  have hDle (j : Fin (k+1)) : D j ≤ Dall :=
    Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ j)
  let N := M * ENNReal.ofReal Dall
  refine ⟨N,ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top,?_⟩
  intro T hT hZero fCoord hF hFactor
  obtain ⟨a,ha⟩ := actual_source_frames_return_every_same_compact_smooth_native_tensor
    S hFrame hGeom hν p k T hT V hV hZero
  refine ⟨a,ha,?_⟩
  intro l
  let J := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l.val
  let f := fun z => ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
    ‖sameOrdinaryWord (List.ofFn word) fCoord z‖
  have hWord (word : List (Fin 4)) : ContDiffOn ℝ ∞ (sameOrdinaryWord word fCoord) U :=
    same_ordinary_ordered_reads_are_smooth_on_the_actual_open_chart U hU fCoord hF word
  have hfCont : ContinuousOn f L := by
    apply continuousOn_finset_sum
    intro j _
    apply continuousOn_finset_sum
    intro word _
    exact ((hWord (List.ofFn word)).continuousOn.mono hLU).norm
  have hf : AEStronglyMeasurable f flat := hfCont.aestronglyMeasurable hL.measurableSet
  have hJ : AEStronglyMeasurable J S.measure :=
    (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame (fun _ => 1)
      measurable_const p l.val T hT).aestronglyMeasurable
  have hJSupport : Function.support (fun q => ‖J q‖) ⊆ V := by
    intro q hq
    by_contra hqV
    have hz := actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      T V hV.isClosed hZero l.val q hqV
    exact hq (by change ‖J q‖ = 0; rw [show J q = 0 from hz,norm_zero])
  have hPoint : ∀ q ∈ V, ‖‖J q‖‖ ≤ Dall * ‖f (e q)‖ := by
    intro q hq
    have hActual := (Classical.choose_spec (witness l)).2 ⟨T,hT⟩ fCoord hF hFactor (e q) hq.2
    rw [e.left_inv hq.1] at hActual
    have hSums := jet_sum_mono (Nat.le_of_lt_succ l.isLt)
      (fun j word => ‖sameOrdinaryWord (List.ofFn word) fCoord (e q)‖)
      (fun _ _ => norm_nonneg _)
    have hBound := hActual.trans (mul_le_mul (hDle l) hSums
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hDall.le)
    have hNonneg : 0 ≤ f (e q) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    change ‖J q‖ ≤ Dall * f (e q) at hBound
    simpa only [norm_norm,Real.norm_of_nonneg hNonneg] using hBound
  have hIntegralBound := hIntegral (fun q => ‖J q‖) hJ.norm hJSupport f hf Dall hPoint
  rw [eLpNorm_norm _ hJ] at hIntegralBound
  have hSum : eLpNorm f 2 flat ≤ ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
      eLpNorm (sameOrdinaryWord (List.ofFn word) fCoord) 2 flat := by
    have hOuter := eLpNorm_sum_le (μ := flat) (p := (2 : ℝ≥0∞))
      (f := fun j : Fin (k+1) => fun z => ∑ word : Fin j.val → Fin 4,
        ‖sameOrdinaryWord (List.ofFn word) fCoord z‖) (s := Finset.univ) (by norm_num)
    have hOuterFun :
        (∑ j : Fin (k+1), fun z => ∑ word : Fin j.val → Fin 4,
          ‖sameOrdinaryWord (List.ofFn word) fCoord z‖) = f := by
      funext z
      simp only [Finset.sum_apply, f]
    rw [hOuterFun] at hOuter
    refine hOuter.trans (Finset.sum_le_sum fun j _ => ?_)
    have hInner := eLpNorm_sum_le (μ := flat) (p := (2 : ℝ≥0∞))
      (f := fun word : Fin j.val → Fin 4 => fun z =>
        ‖sameOrdinaryWord (List.ofFn word) fCoord z‖) (s := Finset.univ) (by norm_num)
    have hInnerFun :
        (∑ word : Fin j.val → Fin 4, fun z =>
          ‖sameOrdinaryWord (List.ofFn word) fCoord z‖) =
        (fun z => ∑ word : Fin j.val → Fin 4,
          ‖sameOrdinaryWord (List.ofFn word) fCoord z‖) := by
      funext z
      simp only [Finset.sum_apply]
    rw [hInnerFun] at hInner
    refine hInner.trans (Finset.sum_le_sum fun word _ => ?_)
    rw [eLpNorm_norm _ (((hWord (List.ofFn word)).continuousOn.mono hLU).aestronglyMeasurable
      hL.measurableSet)]
  rw [ha]
  exact hIntegralBound.trans (mul_le_mul_right hSum N)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryUniformCoreBounds
