import Pro002V004.EndTimeSplit20261204V001.U10AllRankCompletedChartNorms
import Pro002V004.EndTimeSplit20261204V001.U11AllRankNativePointTimeRead
import KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 2206--2494; declarations and proofs below are unchanged. -/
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
open OriginalASDMeasuredPRO002AllRankCompletedChartNorms
open scoped Topology ContDiff Manifold ENNReal

open private restrictLpOfLe restrictLpOfLe_read local_measure_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeChartMeasurement

universe u

/-- The literal original metric-volume chart has an actual measurable
representative on every open part of its native tensor chart. -/
theorem same_original_open_native_chart_has_its_actual_measured_representative
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (a : P) (V : Set (Model 4)), IsOpen V →
      V ⊆ chartDomain S.bundle S.adjoint a →
      let e := extChartAt (𝓡 4) a
      let B := e.source ∩ e ⁻¹' V
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
      IsOpen B ∧ ∃ c : P → Model 4,
        MeasurePreserving c (S.measure.restrict B) sigma ∧
          c =ᵐ[S.measure.restrict B] e := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P a V hV hVW e B sigma
  have hTarget : V ⊆ e.target := by
    intro z hz
    have h := hVW hz
    rw [chartDomain_full_value] at h
    exact h.1
  have hB : IsOpen B := (continuousOn_extChartAt a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) hV
  have hAe : AEMeasurable e (S.measure.restrict B) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_set
      (show B ⊆ e.source from inter_subset_left)
  let c := hAe.mk e
  have hChart : c =ᵐ[S.measure.restrict B] e := hAe.ae_eq_mk.symm
  have hMap : Measure.map e (S.measure.restrict B) = sigma :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open
      S.metricData.metric a S.measure hGeom.volume V hV hTarget
  refine ⟨hB,c,⟨hAe.measurable_mk,?_⟩,hChart⟩
  exact (Measure.map_congr hChart).trans hMap

/-- Every original native tensor slot has exactly its original CFC norm
in the completed native chart. The chart's measure identity is obtained
from the actual metric volume condition. -/
theorem same_original_all_rank_native_chart_read_has_its_actual_slot_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (a : P) (j : Fin (k+1))
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      let e := extChartAt (𝓡 4) a
      let W := chartDomain S.bundle S.adjoint a
      let B := e.source ∩ e ⁻¹' W
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      (fun q => ‖sobolevLocalLp S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
        ASDDomains.coefficientDimension basis a j x (e q)‖) =ᵐ[S.measure.restrict B]
      fun q => ‖x.val j q‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P p k a j x e W B basis
  have hW : IsOpen W := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  obtain ⟨hB,c,hMeasure,hChart⟩ :=
    same_original_open_native_chart_has_its_actual_measured_representative S hGeom a W hW
      Subset.rfl
  exact same_original_all_rank_completed_chart_read_preserves_each_native_slot_norm
    S hGeom p k a c hB.measurableSet hMeasure hChart j x

/-- The same norm statement persists under the exact density restriction
to a smaller native chart. -/
theorem same_original_all_rank_smaller_native_chart_read_has_its_actual_slot_norm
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
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a) (j : Fin (k+1))
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      let e := extChartAt (𝓡 4) a
      let B := e.source ∩ e ⁻¹' V
      (fun q => ‖sameSmallerNativeChartRead S hGeom p k a V hV hVW j x (e q)‖)
        =ᵐ[S.measure.restrict B] fun q => ‖x.val j q‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P p k a V hV hVW j x e B
  let W := chartDomain S.bundle S.adjoint a
  let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
    (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
  let full := sobolevLocalLp S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
      ASDDomains.coefficientDimension basis a j x
  have hRestriction :
      (fun z => sameSmallerNativeChartRead S hGeom p k a V hV hVW j x z) =ᵐ[sigma] full :=
    restrictLpOfLe_read _ _
  obtain ⟨_hB,c,hMeasure,hChart⟩ :=
    same_original_open_native_chart_has_its_actual_measured_representative S hGeom a V hV hVW
  have hBWhole : B ⊆ e.source ∩ e ⁻¹' W := by
    intro q hq
    exact ⟨hq.1,hVW hq.2⟩
  have hNorm := ae_mono (Measure.restrict_mono hBWhole le_rfl)
    (same_original_all_rank_native_chart_read_has_its_actual_slot_norm S hGeom p k a j x)
  filter_upwards [hMeasure.quasiMeasurePreserving.ae hRestriction,hChart,hNorm]
    with q hRead hChartq hq
  rw [hChartq] at hRead
  rw [hRead]
  exact hq

/-- Restricting the actual native chart read is continuous on the
original native completion. -/
theorem same_original_all_rank_smaller_native_chart_read_is_continuous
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
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a) (j : Fin (k+1)),
      Continuous (sameSmallerNativeChartRead S hGeom p k a V hV hVW j) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  intro _P p k a V hV hVW j
  unfold sameSmallerNativeChartRead
  exact (restrictLpOfLe _).continuous.comp
    (sobolevLocalLp_lipschitz S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
      ASDDomains.coefficientDimension (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
      a j).continuous

/-- The smaller completed read of an original core tensor remains its
literal smooth covariant chart read at every tensor rank and order. -/
theorem same_original_all_rank_smaller_native_chart_read_of_core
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
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a) (j : Fin (k+1))
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
      (fun z => sameSmallerNativeChartRead S hGeom p k a V hV hVW j
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k b) z) =ᵐ[sigma]
        localReadout S.bundle S.adjoint S.metricData.metric a
          (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint b.val.val b.val.property.1 j.val) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  intro _P p k a V hV hVW j b sigma
  let density := AdjointCoordinateDensity.density S.completion S.metricData.metric a
  have hLe : sigma ≤ LocalWeightedMatrixIBP.localWeightedVolume
      (chartDomain S.bundle S.adjoint a) density := by
    change LocalWeightedMatrixIBP.localWeightedVolume V density ≤
      LocalWeightedMatrixIBP.localWeightedVolume (chartDomain S.bundle S.adjoint a) density
    rw [← local_measure_restrict density hV.measurableSet hVW]
    exact Measure.restrict_le_self
  have hFull :
      (fun z => sobolevLocalLp S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
        ASDDomains.coefficientDimension (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) a j
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k b) z) =ᵐ[
            LocalWeightedMatrixIBP.localWeightedVolume
              (chartDomain S.bundle S.adjoint a) density]
        localReadout S.bundle S.adjoint S.metricData.metric a
          (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint b.val.val b.val.property.1 j.val) := by
    rw [sobolevLocalLp_ofCore]
    exact (coreLocal_memLp S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k hGeom.volume ASDDomains.coefficientDimension
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) a j b).coeFn_toLp
  exact (restrictLpOfLe_read _ _).trans (ae_mono hLe hFull)

/-- The actual local CFC change of frame preserves the norm of a
difference of full tensors; this is the same pointwise metric norm. -/
theorem same_original_tensor_chart_difference_has_the_same_full_native_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (a q : P) (T U : ASDAdjoint.CovariantTensor S.bundle p),
      q ∈ (extChartAt (𝓡 4) a).source →
      (extChartAt (𝓡 4) a) q ∈ chartDomain S.bundle S.adjoint a →
      ‖localReadout S.bundle S.adjoint S.metricData.metric a
          (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T ((extChartAt (𝓡 4) a) q) -
        localReadout S.bundle S.adjoint S.metricData.metric a
          (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) U ((extChartAt (𝓡 4) a) q)‖ =
      ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q) -
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (U q)‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P p a q T U hSource hChart
  have h := localReadout_norm_oldCFC S.bundle S.adjoint S.metricData.metric a
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) ASDDomains.coefficientBasis
    (T-U) ((extChartAt (𝓡 4) a) q) hChart
  rw [(extChartAt (𝓡 4) a).left_inv hSource] at h
  simpa only [map_sub,Pi.sub_apply] using h

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeChartMeasurement
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
