import Pro002V004.EndTimeSplit20261204V001.U13AllRankNativeChartVectors
import Pro002V004.EndTimeSplit20261204V001.U14AllRankSmoothJetCompletion

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 2852--3211; declarations and proofs below are unchanged. -/
noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open AdjointLocalCoreCompletion AdjointTensorChartReadout
open OriginalASDDataToCoulombQuotient
open OriginalASDMeasuredPRO002AllRankCompletedChartNorms
open OriginalASDMeasuredPRO002AllRankNativeChartMeasurement
open OriginalASDMeasuredPRO002AllRankNativeChartVectors
open OriginalASDMeasuredPRO002AllRankSmoothJetCompletion
open scoped Topology ContDiff Manifold ENNReal

open private restrictLp restrictLp_read chart_zero_limit_eq from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
open private dense_subtype_of_core_range from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeLocalJetCompletion

universe u

/-- A local smooth approximation with the actual original zero tensor
identifies every completed native jet. The auxiliary point map is used
only to compare the literal zero tensors; all higher identities follow
from the original Green equations and the original chart density. -/
theorem same_original_all_rank_local_smooth_jet_completion_matches_the_native_slots
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (a : P) (V : Set (Model 4)) (hV : IsOpen V)
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a),
      let e := extChartAt (𝓡 4) a
      let B := e.source ∩ e ⁻¹' V
      let muB := S.measure.restrict B
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let Pslot := fun j : Fin (k+1) => CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p j.val
    ∀ (c : P → Model 4), MeasurePreserving c muB sigma →
      c =ᵐ[muB] e →
    ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n)),
      let F := fun (j : Fin (k+1)) (n : ℕ) =>
        localReadout S.bundle S.adjoint S.metricData.metric a basis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint (T n) (hT n) j.val)
    ∀ (w : (j : Fin (k+1)) → ℕ → Lp (Pslot j) 2 muB)
      (wLim : (j : Fin (k+1)) → Lp (Pslot j) 2 muB),
      (∀ j, Tendsto (w j) atTop (𝓝 (wLim j))) →
      (∀ j n, ∀ᵐ q ∂muB, ‖F j n (c q)‖ = ‖w j n q‖) →
      (∀ j n m, ∀ᵐ q ∂muB,
        ‖F j n (c q)-F j m (c q)‖ = ‖w j n q-w j m q‖) →
    ∀ (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
      (R : P → Pslot 0 →L[ℝ] Pslot 0),
      (∀ᵐ q ∂muB, x.val 0 q = R q (wLim 0 q)) →
      (∀ n, ∀ᵐ q ∂muB,
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T n q) = R q (w 0 n q)) →
      ∀ j : Fin (k+1), (fun q => ‖x.val j q‖) =ᵐ[muB]
        fun q => ‖wLim j q‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P p k a V hV hVW e B muB sigma basis Pslot c hMeasure hChart T hT F
    w wLim hw hNorm hDiff x R hZero hTensor
  obtain ⟨l,lLim,hLocal,hLocalLimit,hNormLimit,hGreen⟩ :=
    same_original_all_rank_smooth_jets_close_in_the_same_native_chart
      p S k a V hV hVW c hMeasure T hT w wLim hw hNorm hDiff
  let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let core : Core → Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  have hDense : DenseRange core := dense_subtype_of_core_range
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
  obtain ⟨coreValues,hCoreValues,hCoreLimit⟩ := mem_closure_iff_seq_limit.mp (hDense x)
  choose b hbValue using hCoreValues
  have hb : Tendsto (fun n => core (b n)) atTop (𝓝 x) := by
    have hSame : (fun n => core (b n)) = coreValues := funext hbValue
    simpa only [hSame] using hCoreLimit
  let read := fun (j : Fin (k+1)) (y : Native) =>
    sameSmallerNativeChartRead S hGeom p k a V hV hVW j y
  let slot : Native → Lp (Pslot 0) 2 muB :=
    fun y => restrictLp S.measure B (y.val 0)
  have hSlot : Continuous slot := (restrictLp S.measure B).continuous.comp
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).comp continuous_subtype_val)
  have hRead : Continuous (read 0) :=
    same_original_all_rank_smaller_native_chart_read_is_continuous S hGeom p k a V hV hVW 0
  let z : ℕ → P → Pslot (0 : Fin (k+1)) := fun (n : ℕ) (q : P) =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T n q)
  have hB : IsOpen B := (continuousOn_extChartAt a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) hV
  have hCoreRead (n : ℕ) :
      (fun q => (core (b n)).val 0 q) =ᵐ[S.measure]
        fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis ((b n).val.val q) := by
    have h := ((b n).val.property.2 (0 : Fin (k+1))).coeFn_toLp
    have hLiteral := original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (b n).val.val (b n).val.property.1 0
    filter_upwards [h] with q hq
    change (core (b n)).val 0 q = _ at hq
    rw [hq]
    simpa only [Fin.val_zero,AdjointHigherCovariantJets.smoothJetTensor_zero] using
      (congrFun hLiteral q).symm
  have hLocalCore (n : ℕ) :
      (fun z => read 0 (core (b n)) z) =ᵐ[sigma]
        localReadout S.bundle S.adjoint S.metricData.metric a basis (b n).val.val := by
    have h := same_original_all_rank_smaller_native_chart_read_of_core
      S hGeom p k a V hV hVW 0 (b n)
    simpa only [Fin.val_zero,AdjointHigherCovariantJets.smoothJetTensor_zero] using h
  have hLocalT (n : ℕ) :
      (fun z => l 0 n z) =ᵐ[sigma]
        localReadout S.bundle S.adjoint S.metricData.metric a basis (T n) := by
    have h := hLocal 0 n
    simpa only [Fin.val_zero,AdjointHigherCovariantJets.smoothJetTensor_zero] using h
  have hDistance (n : ℕ) : ∀ᵐ q ∂muB,
      ‖read 0 (core (b n)) (c q)-l 0 n (c q)‖ =
        ‖slot (core (b n)) q-z n q‖ := by
    filter_upwards [hMeasure.quasiMeasurePreserving.ae (hLocalCore n),
      hMeasure.quasiMeasurePreserving.ae (hLocalT n),hChart,
      ae_restrict_mem hB.measurableSet,
      restrictLp_read B ((core (b n)).val 0),ae_restrict_of_ae (hCoreRead n)]
      with q hCoreLocalq hLocalTq hChartq hq hSlotq hCoreq
    rw [hChartq] at hCoreLocalq hLocalTq
    rw [hChartq,hCoreLocalq,hLocalTq]
    change ‖localReadout S.bundle S.adjoint S.metricData.metric a
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (b n).val.val ((extChartAt (𝓡 4) a) q) -
      localReadout S.bundle S.adjoint S.metricData.metric a
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (T n) ((extChartAt (𝓡 4) a) q)‖ = _
    rw [same_original_tensor_chart_difference_has_the_same_full_native_norm
      S p a q (b n).val.val (T n) hq.1 (hVW hq.2)]
    change _ = ‖restrictLp S.measure B ((core (b n)).val 0) q-z n q‖
    rw [hSlotq,hCoreq]
    rfl
  have hLimitZero : ∀ᵐ q ∂muB,
      (ContinuousLinearMap.id ℝ (Pslot 0)) (slot x q) = R q (wLim 0 q) := by
    filter_upwards [restrictLp_read B (x.val 0),hZero] with q hq hz
    exact hq.trans hz
  have hZeroLocal : lLim 0 = read 0 x := by
    symm
    exact chart_zero_limit_eq hMeasure
      (fun _ => ContinuousLinearMap.id ℝ (Pslot 0)) R
      (fun n => slot (core (b n))) (w 0) (slot x) (wLim 0)
      (fun n => read 0 (core (b n))) (l 0) (read 0 x) (lLim 0)
      ((hSlot.tendsto x).comp hb) (hw 0) ((hRead.tendsto x).comp hb)
      (hLocalLimit 0) (Filter.Eventually.of_forall (fun _ => Function.injective_id))
      hLimitZero z hTensor hDistance
  have hAll := same_original_all_rank_native_zero_and_green_chain_determine_every_local_slot
    S hGeom p k a V hV hVW x lLim hZeroLocal hGreen
  intro j
  have hNative := same_original_all_rank_smaller_native_chart_read_has_its_actual_slot_norm
    S hGeom p k a V hV hVW j x
  filter_upwards [hNormLimit j,hNative,hChart] with q hLimitq hNativeq hChartq
  rw [hAll j,hChartq] at hLimitq
  exact hNativeq.symm.trans hLimitq

/-- The same completion retains every actual native tensor vector, so the
first jet can be used in the literal original reference equation. -/
theorem same_original_all_rank_local_smooth_jet_completion_matches_every_native_tensor_slot
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (a : P) (V : Set (Model 4)) (hV : IsOpen V)
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a),
      let e := extChartAt (𝓡 4) a
      let B := e.source ∩ e ⁻¹' V
      let muB := S.measure.restrict B
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let Pslot := fun j : Fin (k+1) => CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p j.val
    ∀ (c : P → Model 4), MeasurePreserving c muB sigma →
      c =ᵐ[muB] e →
    ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n)),
      let F := fun (j : Fin (k+1)) (n : ℕ) =>
        localReadout S.bundle S.adjoint S.metricData.metric a basis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint (T n) (hT n) j.val)
    ∀ (w : (j : Fin (k+1)) → ℕ → Lp (Pslot j) 2 muB)
      (wLim : (j : Fin (k+1)) → Lp (Pslot j) 2 muB),
      (∀ j, Tendsto (w j) atTop (𝓝 (wLim j))) →
      (∀ j n, ∀ᵐ q ∂muB, ‖F j n (c q)‖ = ‖w j n q‖) →
      (∀ j n m, ∀ᵐ q ∂muB,
        ‖F j n (c q)-F j m (c q)‖ = ‖w j n q-w j m q‖) →
    ∀ (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
      (R : (j : Fin (k+1)) → P → Pslot j →L[ℝ] Pslot j),
      (∀ᵐ q ∂muB, x.val 0 q = R 0 q (wLim 0 q)) →
      (∀ j n, ∀ᵐ q ∂muB,
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (T n) j.val q =
            R j q (w j n q)) →
      ∀ j : Fin (k+1), (fun q => x.val j q) =ᵐ[muB]
        fun q => R j q (wLim j q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P p k a V hV hVW e B muB sigma basis Pslot c hMeasure hChart T hT F
    w wLim hw hNorm hDiff x R hZero hTensor
  have hTensorZero (n : ℕ) : ∀ᵐ q ∂muB,
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T n q) = R 0 q (w 0 n q) := by
    have hLiteral := original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (T n) (hT n) 0
    filter_upwards [hTensor 0 n] with q hq
    have hZeroRead := congrFun hLiteral q
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hZeroRead
    exact hZeroRead.trans hq
  obtain ⟨l,lLim,hLocal,hLocalLimit,hNormLimit,hGreen⟩ :=
    same_original_all_rank_smooth_jets_close_in_the_same_native_chart
      p S k a V hV hVW c hMeasure T hT w wLim hw hNorm hDiff
  let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let core : Core → Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  have hDense : DenseRange core := dense_subtype_of_core_range
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
  obtain ⟨coreValues,hCoreValues,hCoreLimit⟩ := mem_closure_iff_seq_limit.mp (hDense x)
  choose b hbValue using hCoreValues
  have hb : Tendsto (fun n => core (b n)) atTop (𝓝 x) := by
    have hSame : (fun n => core (b n)) = coreValues := funext hbValue
    simpa only [hSame] using hCoreLimit
  let read := fun (j : Fin (k+1)) (y : Native) =>
    sameSmallerNativeChartRead S hGeom p k a V hV hVW j y
  let slot : Native → Lp (Pslot 0) 2 muB :=
    fun y => restrictLp S.measure B (y.val 0)
  have hSlot : Continuous slot := (restrictLp S.measure B).continuous.comp
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).comp continuous_subtype_val)
  have hRead : Continuous (read 0) :=
    same_original_all_rank_smaller_native_chart_read_is_continuous S hGeom p k a V hV hVW 0
  let z : ℕ → P → Pslot (0 : Fin (k+1)) := fun (n : ℕ) (q : P) =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T n q)
  have hB : IsOpen B := (continuousOn_extChartAt a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) hV
  have hCoreRead (n : ℕ) :
      (fun q => (core (b n)).val 0 q) =ᵐ[S.measure]
        fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis ((b n).val.val q) := by
    have h := ((b n).val.property.2 (0 : Fin (k+1))).coeFn_toLp
    have hLiteral := original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (b n).val.val (b n).val.property.1 0
    filter_upwards [h] with q hq
    change (core (b n)).val 0 q = _ at hq
    rw [hq]
    simpa only [Fin.val_zero,AdjointHigherCovariantJets.smoothJetTensor_zero] using
      (congrFun hLiteral q).symm
  have hLocalCore (n : ℕ) :
      (fun z => read 0 (core (b n)) z) =ᵐ[sigma]
        localReadout S.bundle S.adjoint S.metricData.metric a basis (b n).val.val := by
    have h := same_original_all_rank_smaller_native_chart_read_of_core
      S hGeom p k a V hV hVW 0 (b n)
    simpa only [Fin.val_zero,AdjointHigherCovariantJets.smoothJetTensor_zero] using h
  have hLocalT (n : ℕ) :
      (fun z => l 0 n z) =ᵐ[sigma]
        localReadout S.bundle S.adjoint S.metricData.metric a basis (T n) := by
    have h := hLocal 0 n
    simpa only [Fin.val_zero,AdjointHigherCovariantJets.smoothJetTensor_zero] using h
  have hDistance (n : ℕ) : ∀ᵐ q ∂muB,
      ‖read 0 (core (b n)) (c q)-l 0 n (c q)‖ =
        ‖slot (core (b n)) q-z n q‖ := by
    filter_upwards [hMeasure.quasiMeasurePreserving.ae (hLocalCore n),
      hMeasure.quasiMeasurePreserving.ae (hLocalT n),hChart,
      ae_restrict_mem hB.measurableSet,
      restrictLp_read B ((core (b n)).val 0),ae_restrict_of_ae (hCoreRead n)]
      with q hCoreLocalq hLocalTq hChartq hq hSlotq hCoreq
    rw [hChartq] at hCoreLocalq hLocalTq
    rw [hChartq,hCoreLocalq,hLocalTq]
    change ‖localReadout S.bundle S.adjoint S.metricData.metric a
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (b n).val.val ((extChartAt (𝓡 4) a) q) -
      localReadout S.bundle S.adjoint S.metricData.metric a
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (T n) ((extChartAt (𝓡 4) a) q)‖ = _
    rw [same_original_tensor_chart_difference_has_the_same_full_native_norm
      S p a q (b n).val.val (T n) hq.1 (hVW hq.2)]
    change _ = ‖restrictLp S.measure B ((core (b n)).val 0) q-z n q‖
    rw [hSlotq,hCoreq]
    rfl
  have hLimitZero : ∀ᵐ q ∂muB,
      (ContinuousLinearMap.id ℝ (Pslot 0)) (slot x q) = R 0 q (wLim 0 q) := by
    filter_upwards [restrictLp_read B (x.val 0),hZero] with q hq hz
    exact hq.trans hz
  have hZeroLocal : lLim 0 = read 0 x := by
    symm
    exact chart_zero_limit_eq hMeasure
      (fun _ => ContinuousLinearMap.id ℝ (Pslot 0)) (R 0)
      (fun n => slot (core (b n))) (w 0) (slot x) (wLim 0)
      (fun n => read 0 (core (b n))) (l 0) (read 0 x) (lLim 0)
      ((hSlot.tendsto x).comp hb) (hw 0) ((hRead.tendsto x).comp hb)
      (hLocalLimit 0) (Filter.Eventually.of_forall (fun _ => Function.injective_id))
      hLimitZero z hTensorZero hDistance
  have hAll := same_original_all_rank_native_zero_and_green_chain_determine_every_local_slot
    S hGeom p k a V hV hVW x lLim hZeroLocal hGreen
  intro j
  let point := fun q => sameActualNativePointChartRead S
    (CovariantSobolev.tensorRank p j.val) a q
  have hNative := same_original_all_rank_smaller_native_chart_read_is_its_actual_point_map
    S hGeom p k a V hV hVW c hMeasure hChart j x
  have hActual (n : ℕ) : ∀ᵐ q ∂muB,
      l j n (c q) = (point q).comp (R j q) (w j n q) := by
    have hJet := original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (T n) (hT n) j.val
    filter_upwards [hMeasure.quasiMeasurePreserving.ae (hLocal j n),hChart,
      ae_restrict_mem hB.measurableSet,hTensor j n] with q hLocalq hChartq hq hTensorq
    rw [hChartq] at hLocalq
    change CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (T n) j.val q =
        R j q (w j n q) at hTensorq
    rw [← congrFun hJet q] at hTensorq
    have hPoint := same_actual_native_point_chart_read_has_its_literal_tensor_value
      S (CovariantSobolev.tensorRank p j.val) a q
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint (T n) (hT n) j.val)
        hq.1 (hVW hq.2)
    rw [hTensorq] at hPoint
    rw [hChartq]
    exact hLocalq.trans hPoint.symm
  have hLimit := same_point_linear_relation_survives_the_actual_two_L2_limits hMeasure
    (fun q => (point q).comp (R j q)) (w j) (l j) (wLim j) (lLim j)
      (hw j) (hLocalLimit j) hActual
  filter_upwards [hLimit,hNative,ae_restrict_mem hB.measurableSet] with q hLimitq hNativeq hq
  rw [hAll j] at hLimitq
  apply same_actual_native_point_chart_read_is_injective S
    (CovariantSobolev.tensorRank p j.val) a q hq.1 (hVW hq.2)
  exact hNativeq.symm.trans hLimitq

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeLocalJetCompletion
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
