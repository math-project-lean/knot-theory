import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeSobolevLocalization

import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndPlateauLocalization

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalActualCompactChartRegionalScalarL2

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem original_actual_compact_chart_L2_by_regional_native_scalar_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {r s : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel)
      (Q : Set (Model 4)), IsCompact Q → Q ⊆ AdjointTensorChartReadout.chartDomain E J a →
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ (Ω : Set (ASDGeometry.Complement G)), MeasurableSet Ω →
      (∀ z ∈ Q, (extChartAt (𝓡 4) a).symm z ∈ Ω) →
    ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖) (μ.restrict Ω) →
      eLpNorm (AdjointTensorChartReadout.localReadout E J g a bF T) 2 (volume.restrict Q) ≤
        M * eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖) 2 (μ.restrict Ω) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r s g a μ hμ bF b Q hQ hs
  have hQt : Q ⊆ (extChartAt (𝓡 4) a).target := fun z hz => (hs hz).1
  obtain ⟨c,hc,hcμ⟩ := original_compact_positive_density_measure_bound
    (AdjointTensorChartReadout.chartDomain E J a) Q hQ hs
    (AdjointCoordinateDensity.density G g a)
    ((AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.mono hQt)
    (fun z hz => AdjointCoordinateDensity.density_pos g a z (hQt hz))
  refine ⟨c ^ (1/2 : ℝ),ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc,?_⟩
  intro Ω hΩ hFoot p T hT hNative
  classical
  let U := AdjointTensorChartReadout.chartDomain E J a
  let e := extChartAt (𝓡 4) a
  let D := e.source ∩ e ⁻¹' U
  let N := LocalWeightedMatrixIBP.localWeightedVolume U (AdjointCoordinateDensity.density G g a)
  let F := AdjointTensorChartReadout.localReadout E J g a bF T
  let f := Q.indicator F
  let H : ASDGeometry.Complement G → ℝ := fun q =>
    ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g q b (T q)‖
  let h := Ω.indicator H
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hUt : U ⊆ e.target := fun _ hz => hz.1
  have hDm : MeasurableSet D :=
    ((continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) hU).measurableSet
  have he : AEMeasurable e (μ.restrict D) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hm : Measure.map e (μ.restrict D) = N :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hμ U hU hUt
  have hFQ : AEStronglyMeasurable F (volume.restrict Q) :=
    ((AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT).continuousOn.mono hs).aestronglyMeasurable hQ.measurableSet
  have hfvol : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_indicator_iff hQ.measurableSet).2 hFQ
  have hf : AEStronglyMeasurable f N :=
    AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
      hfvol.restrict
  have hfmap : AEStronglyMeasurable f (Measure.map e (μ.restrict D)) := by
    rw [hm]
    exact hf
  have hcomp : AEStronglyMeasurable (f ∘ e) (μ.restrict D) := hfmap.comp_aemeasurable he
  have hh : AEStronglyMeasurable h μ :=
    (aestronglyMeasurable_indicator_iff hΩ).2 hNative
  have hbound : ∀ᵐ q ∂μ.restrict D, ‖(f ∘ e) q‖ ≤ ‖h q‖ := by
    filter_upwards [ae_restrict_mem hDm] with q hq
    by_cases hz : e q ∈ Q
    · have hqΩ : q ∈ Ω := by
        have ht := hFoot (e q) hz
        change e.symm (e q) ∈ Ω at ht
        simpa only [e.left_inv hq.1] using ht
      have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b T (e q) (hs hz)
      change ‖F (e q)‖ = H (e.symm (e q)) at hn
      have hn' : ‖F (e q)‖ = H q := hn.trans (congrArg H (e.left_inv hq.1))
      have hHnonneg : 0 ≤ H q := norm_nonneg _
      simpa only [Function.comp_apply,f,h,Set.indicator_of_mem hz,Set.indicator_of_mem hqΩ,
        Real.norm_eq_abs,abs_of_nonneg hHnonneg] using hn'.le
    · simp only [Function.comp_apply,f,Set.indicator_of_notMem hz,norm_zero]
      exact norm_nonneg _
  have htransport : eLpNorm f 2 N ≤ eLpNorm H 2 (μ.restrict Ω) := by
    calc
      eLpNorm f 2 N = eLpNorm (f ∘ e) 2 (μ.restrict D) := by
        rw [← hm]
        exact eLpNorm_map_measure hfmap he
      _ ≤ eLpNorm h 2 (μ.restrict D) := eLpNorm_mono_ae hcomp hbound
      _ ≤ eLpNorm h 2 μ := eLpNorm_mono_measure h Measure.restrict_le_self
      _ = eLpNorm H 2 (μ.restrict Ω) := eLpNorm_indicator_eq_eLpNorm_restrict hΩ
  have hEq : f =ᵐ[volume.restrict Q] F := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact Set.indicator_of_mem hz F
  have hLeb : eLpNorm F 2 (volume.restrict Q) ≤ c ^ (1/2 : ℝ) * eLpNorm f 2 N := by
    rw [← eLpNorm_congr_ae hEq]
    convert eLpNorm_le_of_measure_le_smul hcμ (f := f) (p := 2) using 1 <;>
      norm_num [smul_eq_mul,N,U]
  exact hLeb.trans (by gcongr)

#print axioms original_actual_compact_chart_L2_by_regional_native_scalar_norm
run_cmd Lean.logInfo "AGY30:REGULAR_NATIVE_CHART_COMPACT_LEBESGUE_L2_BY_REGIONAL_SCALAR_ORIGINAL_CFC_NORM_L2_ACTUAL_METRIC_VOLUME_MAP_AND_POSITIVE_DENSITY_NO_GLOBAL_TRANSPORTED_VECTOR_AES_OR_CORE_MEMBERSHIP_NOT_GLOBAL_H4_NOT_PASS"
end OriginalActualCompactChartRegionalScalarL2


section OriginalActualRegularChartRegionalJetPoint

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem original_actual_regular_chart_cutoff_point_by_regional_native_jet_norms
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {r s : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Ω : Set (ASDGeometry.Complement G)), MeasurableSet Ω →
      (∀ z ∈ tsupport χ, (extChartAt (𝓡 4) a).symm z ∈ Ω) →
    ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 5, AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)‖) (μ.restrict Ω)) →
    ∀ x : Model 4, χ x = 1 →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g ((extChartAt (𝓡 4) a).symm x) b
          (T ((extChartAt (𝓡 4) a).symm x))‖ₑ ≤
        C * ∑ j : Fin 5, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b
            (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)‖) 2 (μ.restrict Ω) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s g a μ hμ bF b A D p χ hχ hc hs
  obtain ⟨B,hB,hBb⟩ := original_actual_chart_cutoff_point_bound_by_same_jet_L2 E J g A D a bF p χ hχ hc hs
  obtain ⟨M,hM,hMb⟩ := original_actual_compact_chart_L2_by_regional_native_scalar_norm
    E J g a μ hμ bF b (tsupport χ) hc hs
  let v : ℝ≥0∞ := (volume (tsupport χ)) ^ (1/2 : ℝ)
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc.measure_lt_top.ne
  refine ⟨ENNReal.ofReal B*M*v,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hv,?_⟩
  intro Ω hΩ hFoot T hT hNative x hχx
  let L := fun j : Fin 5 => eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)‖) 2 (μ.restrict Ω)
  have hL (j : Fin 5) : eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
      2 (volume.restrict (tsupport χ)) ≤ M*L j :=
    hMb Ω hΩ hFoot (CovariantSobolev.tensorRank p j.val)
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j.val) (hNative j)
  have hxs : x ∈ tsupport χ := subset_closure (by
    change χ x ≠ 0
    rw [hχx]
    exact one_ne_zero)
  have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b T x (hs hxs)
  have hnE := congrArg ENNReal.ofReal hn
  simp only [ofReal_norm] at hnE
  calc
    _ = ‖AdjointTensorChartReadout.localReadout E J g a bF T x‖ₑ := hnE.symm
    _ ≤ ENNReal.ofReal B * (∑ j : Fin 5,
        eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
          2 (volume.restrict (tsupport χ))) * v := hBb T hT x hχx
    _ ≤ ENNReal.ofReal B * (∑ j : Fin 5, M*L j) * v := by
      gcongr with j
      exact hL j
    _ = _ := by
      rw [← Finset.mul_sum]
      ac_rfl

#print axioms original_actual_regular_chart_cutoff_point_by_regional_native_jet_norms
run_cmd Lean.logInfo "AGY30:REGULAR_ORIGINAL_NATIVE_CFC_PHYSICAL_POINT_BY_REGIONAL_SCALAR_JET_NORM_L2_WITH_CONSTANT_BEFORE_REGION_AND_TENSOR_NO_GLOBAL_TRANSPORTED_VECTOR_MEMLP_NOT_END_ANCHOR_COVER_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualRegularChartRegionalJetPoint


section SameOriginalRawRegularRegionalOriginalCoreBound

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 3000000 in
theorem same_original_raw_regular_native_cutoff_point_bound_by_time_source_core_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint q →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω → Ω ⊆ f.source →
      (∀ (z : Model 4),
        z ∈ tsupport χ → (extChartAt (𝓡 4) q).symm z ∈ Ω) →
    ∀ (k : ℕ), 4 ≤ k →
    ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
      (T0 : ASDAdjoint.CovariantTensor S.bundle p)
      (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0),
      (∀ (j : Fin 5) (q : ASDGeometry.Complement S.completion), q ∈ Ω →
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T0 hT0 j.val q)‖ =
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val (f q))‖) →
      ∀ (z : Model 4), χ z = 1 →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric ((extChartAt (𝓡 4) q).symm z) ASDDomains.coefficientBasis
          (T0 ((extChartAt (𝓡 4) q).symm z))‖ₑ ≤
        C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q p χ hχ hc hs
  obtain ⟨C,hC,hCb⟩ := original_actual_regular_chart_cutoff_point_by_regional_native_jet_norms
    S.bundle S.adjoint S.metricData.metric q S.measure hS.volume
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) ASDDomains.coefficientBasis
      S.reference.val.val S.nativeAdjoint p χ hχ hc hs
  refine ⟨C*5,ENNReal.mul_ne_top hC (by norm_num),?_⟩
  intro f hf hmetric Ω hΩ hΩsub hFoot k hk a T0 hT0 hNorm z hχz
  let idx : Fin 5 → Fin (k+1) := fun j => ⟨j.val,lt_of_lt_of_le j.isLt (Nat.succ_le_succ hk)⟩
  let F1 := fun (j : Fin 5) q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val q)
  let r0 := fun (j : Fin 5) q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T0 hT0 j.val q)‖
  have hF1 (j : Fin 5) : MemLp (F1 j) 2 S.measure := by
    rw [show F1 j = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val from
        original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val]
    exact a.val.property.2 (idx j)
  have hReg (j : Fin 5) := same_original_raw_time_isometry_supplies_regional_scalar_norm_L2
    S hS f hf hmetric Ω hΩ hΩsub (F1 j) (hF1 j) (r0 j) (hNorm j)
  have hNative (j : Fin 5) : AEStronglyMeasurable (r0 j) (S.measure.restrict Ω) :=
    (hReg j).1.aestronglyMeasurable
  have hL2 (j : Fin 5) : eLpNorm (r0 j) 2 (S.measure.restrict Ω) ≤
      ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ :=
    (hReg j).2.trans (original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a (idx j))
  have hpoint := hCb Ω hΩ hFoot T0 hT0 hNative z hχz
  calc
    _ ≤ C * ∑ j : Fin 5, eLpNorm (r0 j) 2 (S.measure.restrict Ω) := hpoint
    _ ≤ C * ∑ _j : Fin 5, ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ := by
      gcongr with j
      exact hL2 j
    _ = _ := by norm_num [Finset.sum_const,mul_assoc]

#print axioms same_original_raw_regular_native_cutoff_point_bound_by_time_source_core_norm
run_cmd Lean.logInfo "AGY30:ACTUAL_REGULAR_NATIVE_CHART_CUTOFF_POINT_BOUND_BY_SAME_ORIGINAL_SOURCE_CORE_FULL_JET_NORM_FROM_ACTUAL_TIME_ISOMETRY_AND_REGIONAL_NATIVE_JET_NORM_VALUES_CONSTANT_BEFORE_TRANSLATION_CORE_AND_REGION_NOT_FIXED_PLATEAU_OR_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawRegularRegionalOriginalCoreBound


section SameOriginalRawRegularFixedPlateauSourceCoreTargetPoint

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3600000 in
theorem same_original_raw_fixed_regular_chart_time_translates_core_point_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint q →
      (∀ (z : Model 4),
        z ∈ tsupport χ → (extChartAt (𝓡 4) q).symm z ∈
          originalNativeEndFixedPlateau S.completion side) →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
    ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion),
      f.source = region ∧
      (∀ (w : UnitS3 × Completion.PositiveTime) (ht : 1 < w.2.val)
        (hw : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side w hw) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha w)
            (original_actual_end_time_shift_preserves_complement S.completion side w hw a ha)) ∧
      ∀ (k : ℕ), 4 ≤ k →
      ∀ (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
        (z : Model 4), χ z = 1 →
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric (f ((extChartAt (𝓡 4) q).symm z)) ASDDomains.coefficientBasis
            (c.val.val (f ((extChartAt (𝓡 4) q).symm z)))‖ₑ ≤
          C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro side region hregion hread q p χ hχ hc hs hFoot
  obtain ⟨C,hC,hCb⟩ := same_original_raw_regular_native_cutoff_point_bound_by_time_source_core_norm
    S hS q p χ hχ hc hs
  refine ⟨C,hC,?_⟩
  intro p0 hp0 a ha
  obtain ⟨f,hsource,hmap,hf,hfi,hmetric,hforward,hTensor⟩ :=
    same_original_raw_fixed_plateau_time_pullback_supplies_all_native_jet_norms S hS
      side region hregion hread p0 hp0 a ha
  refine ⟨f,hsource,hforward,?_⟩
  intro k hk c z hχz
  obtain ⟨T0,hT0,hNorm⟩ := hTensor p c.val.val c.val.property.1
  have hΩ : MeasurableSet (originalNativeEndFixedPlateau S.completion side) :=
    (original_native_end_fixed_plateau_isClosed S.completion side).measurableSet
  have hΩsub : originalNativeEndFixedPlateau S.completion side ⊆ f.source := by
    rw [hsource]
    exact original_native_end_fixed_plateau_subset_original_end S.completion side region hread
  have hpoint := hCb f hf hmetric (originalNativeEndFixedPlateau S.completion side) hΩ hΩsub hFoot
    k hk c T0 hT0 (fun j q hq => hNorm q hq j.val) z hχz
  have hts : z ∈ tsupport χ := subset_closure (by
    change χ z ≠ 0
    rw [hχz]
    exact one_ne_zero)
  have hzΩ := hFoot z hts
  have hZero := hNorm ((extChartAt (𝓡 4) q).symm z) hzΩ 0
  simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hZero
  have hZeroE := congrArg ENNReal.ofReal hZero.symm
  have hpoint' := hpoint
  rw [← ofReal_norm] at hpoint'
  convert hZeroE.trans_le hpoint' using 1
  exact (ofReal_norm _).symm

#print axioms same_original_raw_fixed_regular_chart_time_translates_core_point_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SOURCE_CORE_FULL_JET_NORM_CONTROLS_ACTUAL_TIME_TRANSLATED_NATIVE_TENSOR_POINTS_FROM_FIXED_REGULAR_NATIVE_CHART_WITH_CONSTANT_BEFORE_TRANSLATION_AND_CORE_ALL_PULLBACK_JET_NORM_AND_REGIONAL_L2_INPUTS_CONSTRUCTED_NOT_FINITE_ANCHOR_COVER_OR_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawRegularFixedPlateauSourceCoreTargetPoint


section OriginalRegularCutoffInsideNativeOpen

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem original_regular_point_has_chart_cutoff_inside_native_open
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a : ASDGeometry.Complement G) (Ω : Set (ASDGeometry.Complement G)),
      IsOpen Ω → a ∈ Ω →
    ∃ (χ : Model 4 → ℝ) (V : Set (ASDGeometry.Complement G)),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a ∧
      (∀ z ∈ tsupport χ, (extChartAt (𝓡 4) a).symm z ∈ Ω) ∧
      IsOpen V ∧ a ∈ V ∧ V ⊆ Ω ∧ V ⊆ (extChartAt (𝓡 4) a).source ∧
      ∀ y ∈ V, χ ((extChartAt (𝓡 4) a) y) = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a Ω hΩ haΩ
  let e := extChartAt (𝓡 4) a
  let U := AdjointTensorChartReadout.chartDomain E J a
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have haU : e a ∈ U := by
    refine ⟨mem_extChartAt_target a,?_⟩
    change e.symm (e a) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
    rw [e.left_inv (mem_extChartAt_source a)]
    exact mem_baseSet_trivializationAt _ _ a
  let O := U ∩ (e.target ∩ e.symm ⁻¹' Ω)
  have hO : IsOpen O := hU.inter
    ((continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) hΩ)
  have haO : e a ∈ O := by
    refine ⟨haU,mem_extChartAt_target a,?_⟩
    change e.symm (e a) ∈ Ω
    rw [e.left_inv (mem_extChartAt_source a)]
    exact haΩ
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds haO)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  let χ : ContDiffBump (e a) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hsO : tsupport χ ⊆ O := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεO
  let V := e.source ∩ e ⁻¹' Metric.ball (e a) (r/2)
  have hV : IsOpen V :=
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) Metric.isOpen_ball
  refine ⟨χ,V,χ.contDiff,χ.hasCompactSupport,fun z hz => (hsO hz).1,
    fun z hz => (hsO hz).2.2,hV,⟨mem_extChartAt_source a,Metric.mem_ball_self (half_pos hr)⟩,
    ?_,fun _ hy => hy.1,?_⟩
  · intro y hy
    have hχy : χ (e y) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)
    have hys : e y ∈ tsupport χ := subset_closure (by
      change χ (e y) ≠ 0
      rw [hχy]
      exact one_ne_zero)
    have hh := (hsO hys).2.2
    change e.symm (e y) ∈ Ω at hh
    rwa [e.left_inv hy.1] at hh
  · intro y hy
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)

#print axioms original_regular_point_has_chart_cutoff_inside_native_open
run_cmd Lean.logInfo "AGY30:REGULAR_NATIVE_POINT_HAS_FIXED_CHART_CUTOFF_ENTIRE_COMPACT_SUPPORT_FOOTPRINT_INSIDE_PRESCRIBED_NATIVE_OPEN_AND_OPEN_PLATEAU_NEIGHBORHOOD_NOT_FINITE_ANCHOR_COVER_OR_GLOBAL_H4_NOT_PASS"
end OriginalRegularCutoffInsideNativeOpen


section OriginalActualEndShiftCoreBoundNeighborhood

def OriginalEndShiftCoreBoundOn
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    Bool → ℕ → Set (Completion.Ambient disk) → ℝ≥0∞ → Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro side degree V C
  exact ∀ (w : UnitS3 × Completion.PositiveTime) (ht : 1 < w.2.val)
    (hw : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk)),
    ASDGeometry.openEndMap (d := disk) side w ∈ V →
    ∀ (a : ℝ) (ha : 0 ≤ a) (k : ℕ), 4 ≤ k →
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k,
    ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric
        (ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha w)
          (original_actual_end_time_shift_preserves_complement S.completion side w hw a ha))
        ASDDomains.coefficientBasis
        (c.val.val (ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha w)
          (original_actual_end_time_shift_preserves_complement S.completion side w hw a ha)))‖ₑ ≤
      C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k c‖

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_fixed_end_axis_point_has_uniform_shift_core_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ) (s : Completion.Surface disk),
      Completion.surfaceMap disk s ∈ interior
        (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4)) →
    ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ C ≠ ⊤ ∧
        OriginalEndShiftCoreBoundOn S side degree V C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro side region hregion hread q0 degree s hx
  obtain ⟨χ,V,hχ,hc,hs,hFoot,hV,hxV,hVW,hLift⟩ :=
    original_axis_point_has_normal_cover_cutoff_inside_ambient_open S.completion
      (Nat.ne_of_gt hS.metric.1) (S.atlas.charts s).chart
      (Completion.surfaceMap disk s) (S.atlas.covers_surface s) ⟨s,rfl⟩ _ isOpen_interior hx
  have hFootN : ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
      z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈
        originalNativeEndFixedPlateau S.completion side := by
    intro z hz
    change ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart z.val ∈
      (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4))
    exact interior_subset (hFoot z.val hz)
  obtain ⟨C,hC,hCb⟩ := same_original_raw_fixed_cover_time_translates_core_point_bound
    S hS side region hregion hread s q0 degree χ hχ hc hs hFootN
  refine ⟨V,C,hV,hxV,hC,?_⟩
  intro w ht hw hwV a ha k hk c
  obtain ⟨f,hsource,hforward,hbound⟩ := hCb w hw a ha
  obtain ⟨z,hχz,hzy⟩ := hLift (ASDGeometry.endPoint S.completion side w hw) hwV
  have hb := hbound k hk c z hχz
  rw [hzy,hforward w ht hw] at hb
  exact hb

#print axioms same_original_raw_fixed_end_axis_point_has_uniform_shift_core_neighborhood
run_cmd Lean.logInfo "AGY30:FIXED_END_AXIS_ANCHOR_POINT_HAS_AMBIENT_OPEN_NEIGHBORHOOD_AND_FINITE_CONSTANT_CONTROLLING_LITERAL_ORIGINAL_END_TIME_SHIFT_OF_EVERY_CORE_BEFORE_SHIFT_AND_CORE_NOT_FINITE_ANCHOR_COVER_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndShiftCoreBoundNeighborhood


section OriginalActualEndShiftRegularCoreNeighborhood

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_fixed_end_regular_point_has_uniform_shift_core_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (degree : ℕ) (q0 : ASDGeometry.Complement S.completion),
      q0 ∈ interior (originalNativeEndFixedPlateau S.completion side) →
    ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      IsOpen V ∧ q0.val ∈ V ∧ C ≠ ⊤ ∧
        OriginalEndShiftCoreBoundOn S side degree V C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro side region hregion hread degree q0 hq0
  obtain ⟨χ,V,hχ,hc,hs,hFoot,hV,hqV,hVO,hVS,hχV⟩ :=
    original_regular_point_has_chart_cutoff_inside_native_open S.bundle S.adjoint q0
      (interior (originalNativeEndFixedPlateau S.completion side)) isOpen_interior hq0
  have hFootN : ∀ z ∈ tsupport χ, (extChartAt (𝓡 4) q0).symm z ∈
      originalNativeEndFixedPlateau S.completion side := fun z hz => interior_subset (hFoot z hz)
  obtain ⟨C,hC,hCb⟩ := same_original_raw_fixed_regular_chart_time_translates_core_point_bound
    S hS side region hregion hread q0 degree χ hχ hc hs hFootN
  let W : Set (Completion.Ambient disk) := Subtype.val '' V
  have hW : IsOpen W :=
    S.completion.complementOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
  refine ⟨W,C,hW,⟨q0,hqV,rfl⟩,hC,?_⟩
  intro w ht hw hwW a ha k hk c
  let y0 := ASDGeometry.endPoint S.completion side w hw
  obtain ⟨y,hy,hyval⟩ := hwW
  have hyy0 : y = y0 := Subtype.ext hyval
  have hy0 : y0 ∈ V := hyy0 ▸ hy
  obtain ⟨f,hsource,hforward,hbound⟩ := hCb w hw a ha
  have hb := hbound k hk c ((extChartAt (𝓡 4) q0) y0) (hχV y0 hy0)
  rw [(extChartAt (𝓡 4) q0).left_inv (hVS hy0)] at hb
  rw [show f y0 = ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha w)
    (original_actual_end_time_shift_preserves_complement S.completion side w hw a ha) from
      hforward w ht hw] at hb
  exact hb

#print axioms same_original_raw_fixed_end_regular_point_has_uniform_shift_core_neighborhood
run_cmd Lean.logInfo "AGY30:FIXED_END_REGULAR_ANCHOR_POINT_HAS_AMBIENT_OPEN_NEIGHBORHOOD_AND_FINITE_CONSTANT_CONTROLLING_LITERAL_ORIGINAL_END_TIME_SHIFT_OF_EVERY_CORE_BEFORE_SHIFT_AND_CORE_NOT_FINITE_ANCHOR_COVER_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndShiftRegularCoreNeighborhood


section OriginalActualFixedCompactEndAnchor

theorem original_ambient_end_time_two_in_fixed_plateau_interior
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (z : UnitS3 × Completion.PositiveTime) (ht : z.2.val = 2) :
    ASDGeometry.openEndMap (d := disk) side z ∈ interior
      (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4)) := by
  let U := ASDGeometry.openEndMap (d := disk) side ''
    {w : UnitS3 × Completion.PositiveTime | (7/4 : ℝ) < w.2.val ∧ w.2.val < (9/4 : ℝ)}
  have hU : IsOpen U := original_actual_ambient_end_open_slab_isOpen G side (7/4) (9/4)
  have hUK : U ⊆ ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4) := by
    rintro q ⟨w,hw,hwq⟩
    exact ⟨w,⟨hw.1.le,hw.2.le⟩,hwq⟩
  apply interior_maximal hUK hU
  refine ⟨z,?_,rfl⟩
  change (7/4 : ℝ) < z.2.val ∧ z.2.val < (9/4 : ℝ)
  rw [ht]
  norm_num

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2600000 in
theorem same_original_raw_fixed_end_compact_anchor_has_uniform_shift_core_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (A : Set (Completion.Ambient disk)), IsCompact A →
      A ⊆ interior (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4)) →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ OriginalEndShiftCoreBoundOn S side degree A C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro side region hregion hread q0 degree A hA hAW
  classical
  have hlocal : ∀ x : A, ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      IsOpen V ∧ x.val ∈ V ∧ C ≠ ⊤ ∧ OriginalEndShiftCoreBoundOn S side degree V C := by
    intro x
    by_cases haxis : x.val ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,hs⟩ := haxis
      have hsW := hAW x.property
      rw [← hs] at hsW
      obtain ⟨V,C,hV,hsV,hC,hB⟩ :=
        same_original_raw_fixed_end_axis_point_has_uniform_shift_core_neighborhood
          S hS side region hregion hread q0 degree s hsW
      refine ⟨V,C,hV,?_,hC,hB⟩
      rwa [← hs]
    · let q : ASDGeometry.Complement S.completion := ⟨x.val,haxis⟩
      let U := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) ⁻¹'
        interior (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4))
      have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
      have hUΩ : U ⊆ originalNativeEndFixedPlateau S.completion side := by
        intro y hy
        change y.val ∈ (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4))
        change y.val ∈ interior
          (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4)) at hy
        exact interior_subset hy
      have hqΩ : q ∈ interior (originalNativeEndFixedPlateau S.completion side) :=
        interior_maximal hUΩ hU (hAW x.property)
      exact same_original_raw_fixed_end_regular_point_has_uniform_shift_core_neighborhood
        S hS side region hregion hread degree q hqΩ
  choose V C hV hx hC hBound using hlocal
  have hcover : A ⊆ ⋃ x : A, V x := by
    intro x hxA
    exact Set.mem_iUnion.mpr ⟨⟨x,hxA⟩,hx ⟨x,hxA⟩⟩
  obtain ⟨t,ht⟩ := hA.elim_finite_subcover V hV hcover
  refine ⟨∑ x ∈ t, C x,ENNReal.sum_ne_top.mpr (fun x hx => hC x),?_⟩
  intro w ht1 hw hwA a ha k hk c
  obtain ⟨x,hxV⟩ := Set.mem_iUnion.mp (ht hwA)
  obtain ⟨hxt,hwV⟩ := Set.mem_iUnion.mp hxV
  have hb := hBound x w ht1 hw hwV a ha k hk c
  apply hb.trans
  gcongr
  exact Finset.single_le_sum (fun i hi => (show 0 ≤ C i from zero_le)) hxt

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
theorem same_original_raw_time_two_full_ambient_anchor_uniform_shift_core_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ OriginalEndShiftCoreBoundOn S side degree
      (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab 2 2) C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro side region hregion hread q0 degree
  apply same_original_raw_fixed_end_compact_anchor_has_uniform_shift_core_bound
    S hS side region hregion hread q0 degree _
      (original_actual_ambient_end_closed_slab_isCompact S.completion side 2 2 (by norm_num))
  rintro x ⟨z,hz,rfl⟩
  exact original_ambient_end_time_two_in_fixed_plateau_interior S.completion side z (le_antisymm hz.2 hz.1)

#print axioms same_original_raw_fixed_end_compact_anchor_has_uniform_shift_core_bound
#print axioms same_original_raw_time_two_full_ambient_anchor_uniform_shift_core_bound
run_cmd Lean.logInfo "AGY30:FINITE_FULL_AMBIENT_TIME_TWO_ANCHOR_COVER_INCLUDING_AXIS_GIVES_ONE_FINITE_CONSTANT_BEFORE_ALL_TIME_SHIFTS_AND_ORIGINAL_CORES_FOR_LITERAL_ORIGINAL_END_SHIFT_POINT_NOT_YET_GENERAL_TAIL_GLOBAL_H4_OR_FINAL_THEOREM_NOT_PASS"
end OriginalActualFixedCompactEndAnchor


section OriginalActualUniformEndTailCoreH4

theorem original_actual_end_retime_preserves_complement
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
    (t : Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) side (p.1,t) ∉ Set.range (Completion.surfaceMap disk) := by
  cases side with
  | false =>
    change (p.1,t) ∉ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    change p ∉ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hp
    rw [G.innerOpenEnd_surface_preimage] at hp
    exact hp
  | true =>
    change (p.1,t) ∉ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    change p ∉ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hp
    rw [G.outerOpenEnd_surface_preimage] at hp
    exact hp

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_actual_end_time_at_least_two_uniform_core_H4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (k : ℕ), 4 ≤ k →
    ∀ (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
      (p : UnitS3 × Completion.PositiveTime), 2 ≤ p.2.val →
    ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk),
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric (ASDGeometry.endPoint S.completion side p hp)
          ASDDomains.coefficientBasis (c.val.val (ASDGeometry.endPoint S.completion side p hp))‖ₑ ≤
        C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro side region hregion hread q0 degree
  obtain ⟨C,hC,hBound⟩ := same_original_raw_time_two_full_ambient_anchor_uniform_shift_core_bound
    S hS side region hregion hread q0 degree
  refine ⟨C,hC,?_⟩
  intro k hk c p ht hp
  let w : UnitS3 × Completion.PositiveTime := (p.1,⟨2,by change (0 : ℝ)<2; norm_num⟩)
  have hw : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk) :=
    original_actual_end_retime_preserves_complement S.completion side p hp w.2
  have ha : 0 ≤ p.2.val-2 := sub_nonneg.mpr ht
  have hwA : ASDGeometry.openEndMap (d := disk) side w ∈
      ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab 2 2 :=
    ⟨w,⟨le_rfl,le_rfl⟩,rfl⟩
  have hshift : originalCylinderTimeShift (p.2.val-2) ha w = p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (2 : ℝ)+(p.2.val-2) = p.2.val
      ring
  have hb := hBound w (by change (1 : ℝ)<2; norm_num) hw hwA (p.2.val-2) ha k hk c
  have hpoint : ASDGeometry.endPoint S.completion side
      (originalCylinderTimeShift (p.2.val-2) ha w)
        (original_actual_end_time_shift_preserves_complement S.completion side w hw (p.2.val-2) ha) =
      ASDGeometry.endPoint S.completion side p hp := by
    apply Subtype.ext
    exact congrArg (ASDGeometry.openEndMap (d := disk) side) hshift
  let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q =>
    ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)‖ₑ
  exact (congrArg F hpoint).symm.trans_le hb

#print axioms same_original_raw_actual_end_time_at_least_two_uniform_core_H4_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_END_ALL_TIMES_AT_LEAST_TWO_UNIFORM_PHYSICAL_CORE_H4_POINT_BOUND_FROM_FINITE_FULL_AMBIENT_ANCHOR_INCLUDING_AXIS_ORIGINAL_NATIVE_FULL_JET_NORM_CONSTANT_BEFORE_CORE_ORDER_AND_END_POINT_NOT_GLOBAL_BODY_COMBINATION_OR_FINAL_THEOREM_NOT_PASS"
end OriginalActualUniformEndTailCoreH4


section SameOriginalRawGlobalOriginalCoreH4

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
theorem same_original_raw_has_global_uniform_original_core_H4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree k : ℕ), 4 ≤ k →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (q : ASDGeometry.Complement S.completion),
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)‖ₑ ≤
        C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree k hk
  let region : Bool → Set (ASDGeometry.Complement S.completion) := fun side =>
    Subtype.val ⁻¹' (ASDGeometry.openEndMap (d := disk) side ''
      {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
  have hregion (side : Bool) : IsOpen (region side) := by
    have hE : IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
      cases side
      · exact S.completion.innerOpenEnd_openEmbedding
      · exact S.completion.outerOpenEnd_openEmbedding
    have ht : IsOpen {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    exact (hE.isOpenMap _ ht).preimage continuous_subtype_val
  have hread (side : Bool) (q : ASDGeometry.Complement S.completion) :
      q ∈ region side ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q := by
    constructor
    · rintro ⟨z,hz,hzq⟩
      have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [hzq]
        exact q.property
      exact ⟨z,hOff,hz,Subtype.ext hzq⟩
    · rintro ⟨z,hz,ht,rfl⟩
      exact ⟨z,ht,rfl⟩
  have hEnds : ∀ side : Bool, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k)
        (p : UnitS3 × Completion.PositiveTime), 2 ≤ p.2.val →
      ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk),
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric (ASDGeometry.endPoint S.completion side p hp)
            ASDDomains.coefficientBasis (c.val.val (ASDGeometry.endPoint S.completion side p hp))‖ₑ ≤
          C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
    intro side
    obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_end_time_at_least_two_uniform_core_H4_bound
      S hS side (region side) (hregion side) (hread side) q0 degree
    exact ⟨C,hC,hCb k hk⟩
  classical
  choose C hC hBound using hEnds
  obtain ⟨A,hA,hAb⟩ := same_original_raw_compact_body_has_uniform_core_H4_bound S hS q0 degree k hk 2
  refine ⟨A+∑ side : Bool, C side,ENNReal.add_ne_top.mpr
    ⟨hA,ENNReal.sum_ne_top.mpr (fun side _ => hC side)⟩,?_⟩
  intro c q
  by_cases hbody : q.val ∈ originalCompletionCompactBody disk 2
  · apply (hAb c q hbody).trans
    gcongr
    exact le_add_right le_rfl
  · obtain ⟨side,p,ht,hpq⟩ := original_completion_outside_compact_body_on_original_open_end
      S.completion 2 (by norm_num) q hbody
    have hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hpq]
      exact q.property
    have hpoint : ASDGeometry.endPoint S.completion side p hp = q := Subtype.ext hpq
    have hb := hBound side c p ht.le hp
    let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun x =>
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric x ASDDomains.coefficientBasis (c.val.val x)‖ₑ
    have hbq := (congrArg F hpoint).symm.trans_le hb
    apply hbq.trans
    gcongr
    exact (Finset.single_le_sum (fun side _ => (show 0 ≤ C side from zero_le))
      (Finset.mem_univ side)).trans (le_add_left le_rfl)

#print axioms same_original_raw_has_global_uniform_original_core_H4_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_GEOMETRY_ACTUALLY_SUPPLIES_GLOBAL_UNIFORM_PHYSICAL_ORIGINAL_CORE_H4_POINT_BOUND_AT_ALL_NATIVE_POINTS_INCLUDING_AXIS_LIMITS_AND_BOTH_INFINITE_ENDS_USING_SAME_ORIGINAL_FULL_JET_NORM_NOT_SOBOLEV_COMPLETION_ESSENTIAL_BOUND_OR_FINAL_INVERSE_COULOMB_QUOTIENT_NOT_PASS"
end SameOriginalRawGlobalOriginalCoreH4


section OriginalActualL2ClosureLinfty
universe w

theorem original_L2_limit_retains_eventual_Linfty_bound
    {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {F : Type v} [NormedAddCommGroup F]
    (f : ℕ → Lp F 2 μ) (g : Lp F 2 μ) (M : ℝ≥0∞)
    (hfg : Tendsto f atTop (𝓝 g))
    (hBound : ∀ᶠ n in atTop, eLpNorm (f n) ∞ μ ≤ M) :
    eLpNorm g ∞ μ ≤ M := by
  exact eLpNorm_le_of_tendstoInMeasure hBound
    (tendstoInMeasure_of_tendsto_Lp hfg) (fun n => Lp.aestronglyMeasurable (f n))

set_option maxHeartbeats 1000000 in
theorem original_jet_closure_with_core_point_bound_has_zero_readout_Linfty
    {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {F : Type v} [NormedAddCommGroup F]
    {H : Type w} [NormedAddCommGroup H]
    (R : Set H) (proj0 : H → Lp F 2 μ) (hproj0 : Continuous proj0)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hCore : ∀ a ∈ R, eLpNorm (proj0 a) ∞ μ ≤ C * ENNReal.ofReal ‖a‖)
    (a : H) (ha : a ∈ closure R) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ eLpNorm (proj0 a) ∞ μ ≤ M := by
  obtain ⟨seq,hseq,hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp ha
  let M := C * ENNReal.ofReal (‖a‖+1)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  refine ⟨M,hM,?_⟩
  have hsmall : ∀ᶠ n in atTop, ‖seq n‖ ≤ ‖a‖+1 :=
    (((continuous_norm.tendsto a).comp hseq_tendsto).eventually
      (Iio_mem_nhds (lt_add_one ‖a‖))).mono (fun _ hn => hn.le)
  apply original_L2_limit_retains_eventual_Linfty_bound μ (fun n => proj0 (seq n)) (proj0 a) M
    ((hproj0.tendsto a).comp hseq_tendsto)
  filter_upwards [hsmall] with n hn
  apply (hCore (seq n) (hseq n)).trans
  dsimp only [M]
  gcongr

#print axioms original_L2_limit_retains_eventual_Linfty_bound
#print axioms original_jet_closure_with_core_point_bound_has_zero_readout_Linfty
run_cmd Lean.logInfo "AGY30:ACTUAL_L2_LIMIT_AND_JET_CLOSURE_RETAIN_FINITE_ESSENTIAL_SUP_BOUND_FROM_CORE_BOUNDS_WITHOUT_EVALUATING_LP_CLASSES_AT_PREFERRED_POINTS_NOT_YET_ACTUAL_ORIGINAL_SOBOLEV_INSTANTIATION_OR_AREF_BOUND_NOT_PASS"
end OriginalActualL2ClosureLinfty


section SameOriginalRawSobolevZeroJetLinfty

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2600000 in
theorem same_original_raw_actual_Sobolev_zeroJet_memLp_top
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree k : ℕ), 4 ≤ k →
    ∀ a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k,
      MemLp (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k a) ∞ S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree k hk a
  obtain ⟨C,hC,hCb⟩ := same_original_raw_has_global_uniform_original_core_H4_bound S hS q0 degree k hk
  let R := Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint degree k)
  let proj0 : ASDDomains.JetSpace S.measure degree k →
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 2 S.measure :=
    fun x => x (0 : Fin (k+1))
  have hproj0 : Continuous proj0 := PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hCore : ∀ x ∈ R, eLpNorm (proj0 x) ∞ S.measure ≤ C * ENNReal.ofReal ‖x‖ := by
    rintro x ⟨c,rfl⟩
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (proj0 _))]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    have hFn : (fun q => (proj0 (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k c)) q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 :=
      (c.val.property.2 (0 : Fin (k+1))).coeFn_toLp
    filter_upwards [hFn] with q hq
    have hW := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
        c.val.val c.val.property.1 0) q
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hW
    rw [hq,← hW]
    exact hCb c q
  have ha : a.val ∈ closure R := a.property
  obtain ⟨M,hM,hMb⟩ := original_jet_closure_with_core_point_bound_has_zero_readout_Linfty
    S.measure R proj0 hproj0 C hC hCore a.val ha
  rw [memLp_iff]
  exact hMb.trans_lt (lt_top_iff_ne_top.mpr hM)

#print axioms same_original_raw_actual_Sobolev_zeroJet_memLp_top
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_GLOBAL_CORE_H4_ACTUALLY_SUPPLIES_ESSENTIALLY_BOUNDED_ZERO_JET_OF_EVERY_ORIGINAL_SOBOLEV_CLOSURE_ELEMENT_ORDER_AT_LEAST_FOUR_NO_PREFERRED_POINT_EVALUATION_OR_ASSUMED_COMPLETION_EMBEDDING_NOT_YET_WEIGHTED_PHYSICAL_AREF_BOUND_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalRawSobolevZeroJetLinfty


section SameOriginalRawWeightedPhysicalTensorLinfty

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_weighted_physical_tensor_memLp_top
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree k : ℕ), 4 ≤ k →
    ∀ (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (T : ASDAdjoint.CovariantTensor S.bundle degree),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k S.weight a T →
      MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)) ∞ S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree k hk a T hPhys
  have hz := same_original_raw_actual_Sobolev_zeroJet_memLp_top S hS q0 degree k hk a
  have hφ : MemLp S.weight ∞ S.measure := memLp_top_of_bound
    hW.1.1.continuous.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      simpa only [Real.norm_eq_abs,abs_of_pos (hW.1.2.1 q).1] using (hW.1.2.1 q).2)
  have hprod : MemLp (fun q => S.weight q •
      (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k a) q) ∞ S.measure := hφ.smul hz
  let f := fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)
  have hRead (q : ASDGeometry.Complement S.completion) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q = f q := by
    simp [CovariantWeakSobolev.weightedTensor,f,CFCMetricReadout.originalTensorReadout]
  have hEq : f =ᵐ[S.measure] fun q => S.weight q •
      (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k a) q := by
    filter_upwards [hPhys] with q hq
    exact (hRead q).symm.trans hq
  exact (memLp_congr_ae hEq).2 hprod

#print axioms same_original_raw_weighted_physical_tensor_memLp_top
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_WEIGHTED_PHYSICAL_TENSOR_ACTUAL_CFC_READOUT_IS_ESSENTIALLY_BOUNDED_FROM_ORIGINAL_HIGHER_SOBOLEV_ZERO_JET_AND_ORIGINAL_ZERO_LT_WEIGHT_LE_ONE_PHYSICAL_AE_VALUE_NOT_FINAL_SCALAR_INVERSE_COULOMB_QUOTIENT_NOT_PASS"
end SameOriginalRawWeightedPhysicalTensorLinfty


section SameOriginalRawActualARefLinfty

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
theorem same_original_raw_actual_weighted_physical_representative_is_essentially_bounded
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree k : ℕ), 4 ≤ k →
    ∀ (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (T : ASDAdjoint.CovariantTensor S.bundle degree),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k S.weight a T →
      MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)) ∞ S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree k hk a T hPhys
  classical
  by_cases hP : Nonempty (ASDGeometry.Complement S.completion)
  · exact same_original_raw_weighted_physical_tensor_memLp_top S hS hW
      (Classical.choice hP) degree k hk a T hPhys
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp hP
    rw [MeasureTheory.Measure.eq_zero_of_isEmpty S.measure]
    simp [memLp_iff]

set_option synthInstance.maxHeartbeats 150000 in
theorem same_original_raw_actual_aRef_has_original_CFC_Linfty
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (aRef : ASDAdjoint.CovariantTensor S.bundle 1)
      (aH : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order S.weight aH aRef →
      MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (aRef q)) ∞ S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro aRef aH hPhys
  exact same_original_raw_actual_weighted_physical_representative_is_essentially_bounded
    S hS hW 1 S.order hS.order_admissible aH aRef hPhys

#print axioms same_original_raw_actual_weighted_physical_representative_is_essentially_bounded
#print axioms same_original_raw_actual_aRef_has_original_CFC_Linfty
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_AREF_CFC_PHYSICAL_READOUT_ESSENTIALLY_BOUNDED_FROM_SAME_RAW_GEOMETRY_END_WEIGHT_AND_GIVEN_HIGHER_PHYSICAL_REALIZATION_WITHOUT_EXTRA_BASEPOINT_NONEMPTY_EMBEDDING_OR_MEASURABILITY_ASSUMPTION_NOT_FINAL_SCALAR_INVERSE_COULOMB_QUOTIENT_NOT_PASS"
end SameOriginalRawActualARefLinfty


section OriginalEndShiftCoreBoundLiteralValue

theorem original_end_shift_core_bound_on_full_value
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (degree : ℕ) (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      OriginalEndShiftCoreBoundOn S side degree V C ↔
      ∀ (w : UnitS3 × Completion.PositiveTime) (ht : 1 < w.2.val)
    (hw : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk)),
    ASDGeometry.openEndMap (d := disk) side w ∈ V →
    ∀ (a : ℝ) (ha : 0 ≤ a) (k : ℕ), 4 ≤ k →
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k,
    ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric
        (ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha w)
          (original_actual_end_time_shift_preserves_complement S.completion side w hw a ha))
        ASDDomains.coefficientBasis
        (c.val.val (ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha w)
          (original_actual_end_time_shift_preserves_complement S.completion side w hw a ha)))‖ₑ ≤
      C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro side degree V C
  rfl

#print axioms original_end_shift_core_bound_on_full_value
end OriginalEndShiftCoreBoundLiteralValue


end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
