import Pro002V004.EndTimeSplit20261204V001.U15AllRankNativeLocalJetCompletion
import Pro002V004.EndTimeSplit20261204V001.U16AllRankActualTimeJetReads

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 3312--3563; declarations and proofs below are unchanged. -/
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
open OriginalASDMeasuredPRO002AllRankNativeChartMeasurement
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open OriginalASDMeasuredPRO002AllRankActualTimeJetReads
open OriginalASDMeasuredPRO002AllRankNativeLocalJetCompletion
open scoped Topology ContDiff Manifold ENNReal

open private restrictLp restrictLp_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
open private dense_subtype_of_core_range from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankCompletedTimeChart

universe u

/-- Restrict the actual smooth metric isometry to an open piece before
choosing its measurable representative. Both measures remain the original
metric volume, restricted to that piece and its actual image. -/
theorem same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (f : OpenPartialHomeomorph P P),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
    ∀ (B : Set P), IsOpen B → B ⊆ f.source →
      ∃ g : P → P, MeasurePreserving g (S.measure.restrict B) (S.measure.restrict (f '' B)) ∧
        g =ᵐ[S.measure.restrict B] f := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P f hf hMetric B hB hBSource
  let part := f.restrOpen B hB
  have hSource : part.source = B := inter_eq_right.mpr hBSource
  have hTarget : part.target = f '' B := by
    rw [← part.image_source_eq_target,hSource]
    rfl
  have hSmooth : ContMDiffOn (𝓡 4) (𝓡 4) ∞ part part.source := hf.mono inter_subset_left
  have hIso : ∀ q ∈ part.source, ∀ v w : TangentSpace (𝓡 4) q,
      S.metricData.metric.tensor q v w = S.metricData.metric.tensor (part q)
        (mfderiv (𝓡 4) (𝓡 4) part q v) (mfderiv (𝓡 4) (𝓡 4) part q w) :=
    fun q hq => hMetric q hq.1
  have hMap := original_native_smooth_partial_isometry_preserves_original_metric_volume
    S.completion S.metricData.metric S.measure hGeom.volume part hSmooth hIso
  rw [hSource,hTarget] at hMap
  have hAe : AEMeasurable f (S.measure.restrict B) :=
    (hf.continuousOn.mono hBSource).aemeasurable hB.measurableSet
  let g := hAe.mk f
  have hG : g =ᵐ[S.measure.restrict B] f := hAe.ae_eq_mk.symm
  refine ⟨g,⟨hAe.measurable_mk,?_⟩,hG⟩
  exact (Measure.map_congr hG).trans hMap

/-- On a genuine native chart in the original end, matching completed
zero tensors under the actual time map forces the same vector identity
for every native covariant jet. The proof uses the original smooth cores,
one actual local plateau, and the original completed Green equations. -/
theorem same_actual_time_map_transports_every_completed_native_tensor_slot_on_one_chart
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (side : Bool) (region : Set P), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 ×
          ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P), f.source = region →
      MapsTo f region region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz shift hShift)) →
    ∀ (p k : ℕ) (a : P) (V : Set (Model 4)) (hV : IsOpen V)
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a),
      let e := extChartAt (𝓡 4) a
      let B := e.source ∩ e ⁻¹' V
      B ⊆ region →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi → tsupport chi ⊆ region →
      (∀ q ∈ B, chi =ᶠ[𝓝 q] fun _ => 1) →
    ∀ (x y : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      (∀ᵐ q ∂S.measure.restrict B, x.val 0 q =
        sameActualNativePointTimeRead S side f p q (y.val 0 (f q))) →
      ∀ j : Fin (k+1), (fun q => x.val j q) =ᵐ[S.measure.restrict B]
        fun q => sameActualNativePointTimeRead S side f (CovariantSobolev.tensorRank p j.val)
          q (y.val j (f q)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P side region hOpen hRegion shift hShift f hSource hMap hf hfinv hMetric hTime
    p k a V hV hVW e B hBRegion chi hChi hSupport hPlateau x y hZero
  obtain ⟨hB,c,hChartMeasure,hChart⟩ :=
    same_original_open_native_chart_has_its_actual_measured_representative S hGeom a V hV hVW
  have hBSource : B ⊆ f.source := by simpa only [hSource] using hBRegion
  obtain ⟨g,hTimeMeasure,hG⟩ :=
    same_actual_native_partial_isometry_has_its_measured_map_on_each_open_piece
      S hGeom f hf hMetric B hB hBSource
  let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let core : Core → Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  have hDense : DenseRange core := dense_subtype_of_core_range
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
  obtain ⟨coreValues,hCoreValues,hCoreLimit⟩ := mem_closure_iff_seq_limit.mp (hDense y)
  choose b hbValue using hCoreValues
  have hb : Tendsto (fun n => core (b n)) atTop (𝓝 y) := by
    have hSame : (fun n => core (b n)) = coreValues := funext hbValue
    simpa only [hSame] using hCoreLimit
  let T : ℕ → ASDAdjoint.CovariantTensor S.bundle p := fun n q =>
    chi q • originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val q
  have hT (n : ℕ) : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n) :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle S.adjoint side
      region hOpen hRegion f hSource hMap hf hfinv chi hChi hSupport (p := p)
      (b n).val.val (b n).val.property.1
  let R := fun (j : Fin (k+1)) (q : P) =>
    sameActualNativePointTimeRead S side f (CovariantSobolev.tensorRank p j.val) q
  let pull := fun (j : Fin (k+1)) (z : Native) =>
    Lp.compMeasurePreserving g hTimeMeasure (restrictLp S.measure (f '' B) (z.val j))
  let w := fun (j : Fin (k+1)) (n : ℕ) => pull j (core (b n))
  let wLim := fun (j : Fin (k+1)) => pull j y
  have hPull (j : Fin (k+1)) : Continuous (pull j) :=
    (Lp.isometry_compMeasurePreserving hTimeMeasure).continuous.comp
      ((restrictLp S.measure (f '' B)).continuous.comp
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val))
  have hw (j : Fin (k+1)) : Tendsto (w j) atTop (𝓝 (wLim j)) :=
    ((hPull j).tendsto y).comp hb
  have hPullRead (j : Fin (k+1)) (z : Native) :
      (fun q => pull j z q) =ᵐ[S.measure.restrict B] fun q => z.val j (f q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (restrictLp S.measure (f '' B) (z.val j)) hTimeMeasure,
      hTimeMeasure.quasiMeasurePreserving.ae (restrictLp_read (f '' B) (z.val j)),hG]
      with q hComp hRestrict hGq
    exact hComp.trans (hRestrict.trans (congrArg _ hGq))
  have hTensor (j : Fin (k+1)) (n : ℕ) : ∀ᵐ q ∂S.measure.restrict B,
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (T n) j.val q =
          R j q (w j n q) := by
    have hCore := ((b n).val.property.2 j).coeFn_toLp
    filter_upwards [ae_restrict_mem hB.measurableSet,hPullRead j (core (b n)),
      hTimeMeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae hCore),hG]
      with q hq hWq hCoreq hGq
    rw [hGq] at hCoreq
    have hGerm : ∀ᶠ z in 𝓝 q, T n z =
        originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val z := by
      filter_upwards [hPlateau q hq] with z hz
      change chi z = 1 at hz
      change chi z •
        originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val z = _
      rw [hz]
      exact one_smul ℝ (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) (b n).val.val z)
    have hActual := same_actual_time_tensor_germ_has_its_literal_native_jet_read
      S hGeom side region hOpen hRegion shift hShift f hSource hMap hf hfinv hMetric hTime
        p (T n) (b n).val.val (hT n) (b n).val.property.1 q (hBRegion hq) hGerm j.val
    change (core (b n)).val j (f q) = _ at hCoreq
    rw [hWq,hCoreq]
    exact hActual
  let F := fun (j : Fin (k+1)) (n : ℕ) =>
    localReadout S.bundle S.adjoint S.metricData.metric a
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint (T n) (hT n) j.val)
  have hRNorm (j : Fin (k+1)) (q : P) (hq : q ∈ B) (z) : ‖R j q z‖ = ‖z‖ :=
    same_actual_native_point_time_read_preserves_the_full_original_norm
      S side region hRegion f hMap (fun q hq => hMetric q (hSource.symm ▸ hq))
        (CovariantSobolev.tensorRank p j.val) q (hBRegion hq) z
  have hNorm (j : Fin (k+1)) (n : ℕ) : ∀ᵐ q ∂S.measure.restrict B,
      ‖F j n (c q)‖ = ‖w j n q‖ := by
    filter_upwards [hChart,ae_restrict_mem hB.measurableSet,hTensor j n]
      with q hChartq hq hTensorq
    rw [hChartq]
    have hLocal := localReadout_norm_oldCFC S.bundle S.adjoint S.metricData.metric a
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint (T n) (hT n) j.val) (e q) (hVW hq.2)
    rw [e.left_inv hq.1] at hLocal
    rw [hLocal,congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (T n) (hT n) j.val) q,hTensorq]
    exact hRNorm j q hq _
  have hDiff (j : Fin (k+1)) (n m : ℕ) : ∀ᵐ q ∂S.measure.restrict B,
      ‖F j n (c q)-F j m (c q)‖ = ‖w j n q-w j m q‖ := by
    filter_upwards [hChart,ae_restrict_mem hB.measurableSet,hTensor j n,hTensor j m]
      with q hChartq hq hTn hTm
    rw [hChartq]
    rw [same_original_tensor_chart_difference_has_the_same_full_native_norm
      S (CovariantSobolev.tensorRank p j.val) a q
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint (T n) (hT n) j.val)
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint (T m) (hT m) j.val) hq.1 (hVW hq.2)]
    rw [congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (T n) (hT n) j.val) q,
      congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint (p := p)
        (T m) (hT m) j.val) q,hTn,hTm,← map_sub]
    exact hRNorm j q hq _
  have hZeroW : ∀ᵐ q ∂S.measure.restrict B, x.val 0 q = R 0 q (wLim 0 q) := by
    filter_upwards [hZero,hPullRead 0 y] with q hZeroq hWq
    rw [hWq]
    exact hZeroq
  have hCompleted :=
    same_original_all_rank_local_smooth_jet_completion_matches_every_native_tensor_slot
      S hGeom p k a V hV hVW c hChartMeasure hChart T hT w wLim hw hNorm hDiff x R hZeroW hTensor
  intro j
  filter_upwards [hCompleted j,hPullRead j y] with q hq hWq
  exact hq.trans (congrArg (R j q) hWq)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankCompletedTimeChart
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
