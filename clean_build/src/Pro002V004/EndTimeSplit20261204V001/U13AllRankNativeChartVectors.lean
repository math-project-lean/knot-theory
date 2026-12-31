import Pro002V004.EndTimeSplit20261204V001.U12AllRankNativeChartMeasurement

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 2499--2752; declarations and proofs below are unchanged. -/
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
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open scoped Topology ContDiff Manifold ENNReal

open private restrictLp restrictLp_read lp_ae_pair_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
open private dense_subtype_of_core_range from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
open private pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeChartVectors

universe u

/-- Pointwise continuous linear relations survive the actual two L²
limits on a measure preserving chart. No uniform bound on the point map
is assumed; the common almost-everywhere subsequence suffices. -/
theorem same_point_linear_relation_survives_the_actual_two_L2_limits
    {M N E F : Type*} [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {mu : Measure M} {sigma : Measure N} {c : M → N}
    (hMeasure : MeasurePreserving c mu sigma)
    (R : M → E →L[ℝ] F)
    (a : ℕ → Lp E 2 mu) (l : ℕ → Lp F 2 sigma)
    (aLim : Lp E 2 mu) (lLim : Lp F 2 sigma)
    (ha : Tendsto a atTop (𝓝 aLim)) (hl : Tendsto l atTop (𝓝 lLim))
    (hRead : ∀ n, ∀ᵐ q ∂mu, l n (c q) = R q (a n q)) :
    ∀ᵐ q ∂mu, lLim (c q) = R q (aLim q) := by
  obtain ⟨seq,_hSeq,hLimits⟩ := lp_ae_pair_limit hMeasure hl ha
  filter_upwards [hLimits,ae_all_iff.mpr hRead] with q hq hReadq
  have hR := ((R q).continuous.tendsto (aLim q)).comp hq.2
  have hSame : (fun n => l (seq n) (c q)) =ᶠ[atTop]
      fun n => R q (a (seq n) q) := Filter.Eventually.of_forall (fun n => hReadq (seq n))
  exact tendsto_nhds_unique hq.1 (hR.congr' hSame.symm)

/-- The literal point change from the original native CFC code to the
actual chart CFC code. All tensor slots are retained. -/
def sameActualNativePointChartRead
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (a q : P),
      EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) →L[ℝ]
        EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P p a q
  let read : ASDAdjoint.CovariantTensor S.bundle p →ₗ[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) :=
    { toFun := fun T => localReadout S.bundle S.adjoint S.metricData.metric a
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T ((extChartAt (𝓡 4) a) q)
      map_add' := by intro T U; simp only [map_add,Pi.add_apply]
      map_smul' := by intro c T; simp only [map_smul,Pi.smul_apply,RingHom.id_apply] }
  exact LinearMap.toContinuousLinearMap (read.comp (sameOriginalPointTensorFieldLinear S p))

theorem same_actual_native_point_chart_read_has_its_literal_tensor_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (a q : P) (T : ASDAdjoint.CovariantTensor S.bundle p),
      q ∈ (extChartAt (𝓡 4) a).source →
      (extChartAt (𝓡 4) a) q ∈ chartDomain S.bundle S.adjoint a →
      sameActualNativePointChartRead S p a q
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q)) =
      localReadout S.bundle S.adjoint S.metricData.metric a
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T ((extChartAt (𝓡 4) a) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P p a q T hSource hChart
  let inverse := sameOriginalPointTensorFieldLinear S p
    (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T q))
  have hInverse : inverse q = T q := pointTensor_readout S.bundle S.adjoint
    S.metricData.metric q p (T q)
  have hNorm := same_original_tensor_chart_difference_has_the_same_full_native_norm
    S p a q inverse T hSource hChart
  rw [hInverse,sub_self,norm_zero] at hNorm
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)

theorem same_actual_native_point_chart_read_preserves_the_full_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (a q : P), q ∈ (extChartAt (𝓡 4) a).source →
      (extChartAt (𝓡 4) a) q ∈ chartDomain S.bundle S.adjoint a →
      ∀ z : EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p),
        ‖sameActualNativePointChartRead S p a q z‖ = ‖z‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P p a q hSource hChart z
  have h := localReadout_norm_oldCFC S.bundle S.adjoint S.metricData.metric a
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) ASDDomains.coefficientBasis
    (sameOriginalPointTensorFieldLinear S p z) ((extChartAt (𝓡 4) a) q) hChart
  rw [(extChartAt (𝓡 4) a).left_inv hSource] at h
  exact h.trans (congrArg norm (readout_pointTensor S.bundle S.adjoint
    S.metricData.metric q p z))

theorem same_actual_native_point_chart_read_is_injective
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (a q : P), q ∈ (extChartAt (𝓡 4) a).source →
      (extChartAt (𝓡 4) a) q ∈ chartDomain S.bundle S.adjoint a →
      Function.Injective (sameActualNativePointChartRead S p a q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P p a q hSource hChart x y hxy
  have h := same_actual_native_point_chart_read_preserves_the_full_norm S p a q hSource hChart (x-y)
  rw [map_sub,hxy,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

/-- Every completed native slot has its literal full vector read in the
same smaller chart, obtained from the original dense core sequence. -/
theorem same_original_all_rank_smaller_native_chart_read_is_its_actual_point_map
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
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
    ∀ (c : P → Model 4), MeasurePreserving c (S.measure.restrict B) sigma →
      c =ᵐ[S.measure.restrict B] e →
    ∀ (j : Fin (k+1))
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      (fun q => sameSmallerNativeChartRead S hGeom p k a V hV hVW j x (c q))
        =ᵐ[S.measure.restrict B]
      fun q => sameActualNativePointChartRead S (CovariantSobolev.tensorRank p j.val) a q
        (x.val j q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P p k a V hV hVW e B sigma c hMeasure hChart j x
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
  let read := sameSmallerNativeChartRead S hGeom p k a V hV hVW j
  let slot : Native → Lp (CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 (S.measure.restrict B) :=
    fun y => restrictLp S.measure B (y.val j)
  have hSlot : Continuous slot := (restrictLp S.measure B).continuous.comp
    ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
  have hRead : Continuous read :=
    same_original_all_rank_smaller_native_chart_read_is_continuous S hGeom p k a V hV hVW j
  have hB : IsOpen B := (continuousOn_extChartAt a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) hV
  have hLiteral (n : ℕ) : ∀ᵐ q ∂S.measure.restrict B,
      read (core (b n)) (c q) =
        sameActualNativePointChartRead S (CovariantSobolev.tensorRank p j.val) a q
          (slot (core (b n)) q) := by
    have hLocal := same_original_all_rank_smaller_native_chart_read_of_core
      S hGeom p k a V hV hVW j (b n)
    have hCore := ((b n).val.property.2 j).coeFn_toLp
    have hJet := original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (b n).val.val (b n).val.property.1 j.val
    filter_upwards [hMeasure.quasiMeasurePreserving.ae hLocal,hChart,
      ae_restrict_mem hB.measurableSet,restrictLp_read B ((core (b n)).val j),
      ae_restrict_of_ae hCore] with q hLocalq hChartq hq hSlotq hCoreq
    rw [hChartq] at hLocalq
    change read (core (b n)) (e q) = _ at hLocalq
    change (core (b n)).val j q = _ at hCoreq
    rw [hChartq,hLocalq,hSlotq,hCoreq,← congrFun hJet q]
    exact (same_actual_native_point_chart_read_has_its_literal_tensor_value
      S (CovariantSobolev.tensorRank p j.val) a q
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint (b n).val.val (b n).val.property.1 j.val)
        hq.1 (hVW hq.2)).symm
  have hLimit := same_point_linear_relation_survives_the_actual_two_L2_limits hMeasure
    (fun q => sameActualNativePointChartRead S (CovariantSobolev.tensorRank p j.val) a q)
    (fun n => slot (core (b n))) (fun n => read (core (b n))) (slot x) (read x)
    ((hSlot.tendsto x).comp hb) ((hRead.tendsto x).comp hb) hLiteral
  filter_upwards [hLimit,restrictLp_read B (x.val j)] with q hq hxq
  exact hq.trans (congrArg _ hxq)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeChartVectors
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
