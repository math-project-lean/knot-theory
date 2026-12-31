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
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4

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

section OriginalAxisEveryPreimageCutoffInsideAmbientOpen

set_option maxHeartbeats 1500000 in
theorem original_axis_every_preimage_cutoff_inside_ambient_open
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (x : Completion.Ambient disk) (hx : x ∈ C.chart.target)
    (haxis : x ∈ Set.range (Completion.surfaceMap disk))
    (W : Set (Completion.Ambient disk)) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (χ : Model 4 → ℝ) (V : Set (Completion.Ambient disk)),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ASDGeometry.uniformizingSource G ν C ∧
      (∀ z ∈ tsupport χ, ASDGeometry.uniformizingMap G ν C z ∈ W) ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ V ⊆ C.chart.target ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C,
        (ASDAdjoint.coverPoint ν C z).val ∈ V → χ z.val = 1 := by
  let a := C.chart.symm x
  have has : a ∈ C.chart.source := C.chart.map_target hx
  have hax : C.chart a = x := C.chart.right_inv hx
  have ha : ASDGeometry.normalProjection a = 0 :=
    (original_normal_projection_zero_iff a).mpr ((C.surface_iff a has).mp (hax ▸ haxis))
  have hO : IsOpen (C.chart.source ∩ C.chart ⁻¹' W) := C.chart.isOpen_inter_preimage hW
  have haO : a ∈ C.chart.source ∩ C.chart ⁻¹' W := ⟨has,by
    change C.chart a ∈ W
    rw [hax]
    exact hxW⟩
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds haO)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hrO : Metric.closedBall a r ⊆ C.chart.source ∩ C.chart ⁻¹' W :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεs
  have hrs : Metric.closedBall a r ⊆ C.chart.source := fun _ hz => (hrO hz).1
  have huBall : ∀ z ∈ Metric.closedBall a r,
      ASDGeometry.normalUniformizingCoordinates ν z ∈ Metric.closedBall a r := by
    intro z hz
    change dist (ASDGeometry.normalUniformizingCoordinates ν z) a ≤ r
    rw [original_normal_uniformizing_dist_from_axis ν a z ha]
    exact hz
  have hsource : Metric.closedBall a r ⊆ ASDGeometry.uniformizingSource G ν C :=
    fun z hz => hrs (huBall z hz)
  let χ : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let V := C.chart '' Metric.ball a (r/2)
  have hsmall : Metric.ball a (r/2) ⊆ C.chart.source :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans (Metric.ball_subset_closedBall.trans hrs)
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source Metric.isOpen_ball hsmall
  refine ⟨χ,V,χ.contDiff,χ.hasCompactSupport,?_,?_,hV,?_,?_,?_,?_⟩
  · rw [χ.tsupport_eq]
    exact hsource
  · intro z hz
    rw [χ.tsupport_eq] at hz
    exact (hrO (huBall z hz)).2
  · exact ⟨a,Metric.mem_ball_self (half_pos hr),hax⟩
  · rintro y ⟨z,hz,rfl⟩
    exact (hrO (Metric.ball_subset_closedBall
      ((Metric.ball_subset_ball (half_le_self hr.le)) hz))).2
  · rintro y ⟨z,hz,rfl⟩
    exact C.chart.map_source (hsmall hz)
  · intro z hz
    obtain ⟨w,hw,hwy⟩ := hz
    have hzU : ASDGeometry.normalUniformizingCoordinates ν z.val ∈ C.chart.source := z.property.1
    have he : ASDGeometry.normalUniformizingCoordinates ν z.val = w :=
      C.chart.injOn hzU (hsmall hw) hwy.symm
    apply χ.one_of_mem_closedBall
    apply Metric.ball_subset_closedBall
    change dist z.val a < r/2
    rw [← original_normal_uniformizing_dist_from_axis ν a z.val ha,he]
    exact hw

#print axioms original_axis_every_preimage_cutoff_inside_ambient_open
run_cmd Lean.logInfo "AGY30:ACTUAL_AXIS_CUTOFF_ENTIRE_SUPPORT_FOOTPRINT_INSIDE_PRESCRIBED_AMBIENT_OPEN_AND_PLATEAU_ONE_ON_EVERY_COVER_PREIMAGE_OF_NATIVE_OPEN_REGION_WITH_SAME_CHART_TARGET_NO_REGIONAL_END_H1_L4_YET_NOT_PASS"
end OriginalAxisEveryPreimageCutoffInsideAmbientOpen


section SameOriginalFullAxisCutoffRegionalNativeH1L4

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_full_axis_cutoff_L4_by_regional_native_first_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q0 : ASDGeometry.Complement S.completion)
      (degree : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω) →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
              (S.measure.restrict Ω)) →
      ∀ (F : Model 4 → OriginalCoverTensorSpace degree),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin degree → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
      eLpNorm (fun z => χ z • F z) 4 volume ≤ C * ∑ j : Fin 2,
        eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
              S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
                2 (S.measure.restrict Ω) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q0 degree χ hχ hc hs
  let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hU : IsOpen U := (S.atlas.charts s).uniformizing_open
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  obtain ⟨L,hL,hLb⟩ := original_actual_full_axis_cover_cutoff_L4_by_same_first_jets
    degree U hU B Γ hB.1 hΓ χ hχ hc hs
  have hex (j : Fin 2) := same_original_raw_off_axis_cover_tensor_eLpNorm_by_regional_native_CFC_norm
    S hS s q0 (CovariantSobolev.tensorRank degree j.val) (tsupport χ) hc hs
  choose M hM hMb using hex
  let Mt := ∑ j : Fin 2, ENNReal.ofReal (M j)
  have hMt : Mt ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => ENNReal.ofReal_ne_top)
  refine ⟨L*Mt,ENNReal.mul_ne_top hL hMt,?_⟩
  intro Ω hΩ hFoot T hT hNative F hFs hF
  let f := originalCoverCovariantTensorJetFamily degree F B Γ
  obtain ⟨hfs,hfr⟩ := hfamily degree T hT F hFs hF
  let N := fun j : Fin 2 => eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2 (S.measure.restrict Ω)
  have hj (j : Fin 2) : eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) ≤ Mt*N j := by
    have h := hMb j Ω hΩ hFoot
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j.val) (hNative j) (f j.val)
          ((hfs j.val).mono (fun z hz => hz.1)) (hfr j.val)
    have hMj : ENNReal.ofReal (M j) ≤ Mt :=
      Finset.single_le_sum (fun i _ => (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (M i) from zero_le))
        (Finset.mem_univ j)
    exact h.trans (by gcongr)
  have hsum : (∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) ≤ Mt*∑ j : Fin 2, N j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hj j)
  calc
    _ ≤ L*∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) := by
      simpa only [Fin.sum_univ_two,f,originalCoverCovariantTensorJetFamily,
        CovariantSobolev.tensorRank] using hLb F hFs
    _ ≤ L*(Mt*∑ j : Fin 2, N j) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

#print axioms same_original_raw_full_axis_cutoff_L4_by_regional_native_first_jet_norm
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_SMOOTH_COVER_CUTOFF_L4_CONTROLLED_BY_SAME_NATIVE_ZERO_FIRST_COVARIANT_JET_SCALAR_NORMS_ON_MEASURABLE_REGION_CONTAINING_SUPPORT_FOOTPRINT_CONSTANT_BEFORE_REGION_TENSOR_LIFT_NO_HIGHER_JETS_NOT_DELETED_AXIS_END_EXTENSION_OR_GLOBAL_SUM_NOT_PASS"
end SameOriginalFullAxisCutoffRegionalNativeH1L4


section OriginalExactRegionalLpClosure
universe w

theorem original_L2_limit_retains_regional_Lp_bound_with_convergent_controls
    {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (hν : ν ≤ μ)
    {F : Type v} [NormedAddCommGroup F]
    (p : ℝ≥0∞) (f : ℕ → Lp F 2 μ) (g : Lp F 2 μ)
    (hfg : Tendsto f atTop (𝓝 g)) (b : ℕ → ℝ≥0∞) (B : ℝ≥0∞)
    (hb : Tendsto b atTop (𝓝 B)) (hbound : ∀ n, eLpNorm (f n) p ν ≤ b n) :
    eLpNorm g p ν ≤ B := by
  obtain ⟨s,hs,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have haeν : ∀ᵐ x ∂ν, Tendsto (fun n => f (s n) x) atTop (𝓝 (g x)) :=
    Filter.Eventually.filter_mono (ae_mono hν) hae
  calc
    _ ≤ atTop.liminf (fun n => eLpNorm (f (s n)) p ν) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun n => (Lp.aestronglyMeasurable (f (s n))).mono_measure hν) g
          ((Lp.aestronglyMeasurable g).mono_measure hν) haeν
    _ ≤ atTop.liminf (fun n => b (s n)) := liminf_le_liminf (Filter.Eventually.of_forall fun n => hbound (s n))
    _ = B := (hb.comp hs.tendsto_atTop).liminf_eq

theorem original_full_jet_closure_retains_exact_regional_Lp_bound
    {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (hν : ν ≤ μ)
    {F : Type v} [NormedAddCommGroup F]
    {H : Type w} [NormedAddCommGroup H]
    (R : Set H) (proj0 : H → Lp F 2 μ) (hproj0 : Continuous proj0)
    (p C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hCore : ∀ a ∈ R, eLpNorm (proj0 a) p ν ≤ C*ENNReal.ofReal ‖a‖)
    (a : H) (ha : a ∈ closure R) :
    eLpNorm (proj0 a) p ν ≤ C*ENNReal.ofReal ‖a‖ := by
  obtain ⟨seq,hseq,hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp ha
  apply original_L2_limit_retains_regional_Lp_bound_with_convergent_controls μ ν hν p
    (fun n => proj0 (seq n)) (proj0 a) ((hproj0.tendsto a).comp hseq_tendsto)
      (fun n => C*ENNReal.ofReal ‖seq n‖) _ _ (fun n => hCore (seq n) (hseq n))
  exact (((ENNReal.continuous_const_mul hC).comp
    (ENNReal.continuous_ofReal.comp continuous_norm)).tendsto a).comp hseq_tendsto

#print axioms original_L2_limit_retains_regional_Lp_bound_with_convergent_controls
#print axioms original_full_jet_closure_retains_exact_regional_Lp_bound
end OriginalExactRegionalLpClosure

section SameOriginalSobolevCompactNativeL4

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_actual_Sobolev_compact_zeroJet_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (B : Set (Completion.Ambient disk)), IsCompact B →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k,
        eLpNorm (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k a) 4
            (S.measure.restrict {q : ASDGeometry.Complement S.completion | q.val ∈ B}) ≤ C*ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree B hB
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_compact_ambient_core_L4_bound S hS q0 degree B hB
  refine ⟨C,hC,?_⟩
  intro k hk a
  let μB := S.measure.restrict {q : ASDGeometry.Complement S.completion | q.val ∈ B}
  let R := Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint degree k)
  let proj0 : ASDDomains.JetSpace S.measure degree k →
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 2 S.measure :=
    fun x => x (0 : Fin (k+1))
  have hproj0 : Continuous proj0 := PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hCore : ∀ x ∈ R, eLpNorm (proj0 x) 4 μB ≤ C*ENNReal.ofReal ‖x‖ := by
    rintro x ⟨c,rfl⟩
    have hFn : (fun q => (proj0 (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k c)) q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 :=
      (c.val.property.2 (0 : Fin (k+1))).coeFn_toLp
    have he := original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 0
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at he
    rw [← he] at hFn
    rw [eLpNorm_congr_ae (Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hFn)]
    exact hCb k hk c
  have hb := original_full_jet_closure_retains_exact_regional_Lp_bound S.measure μB Measure.restrict_le_self
    R proj0 hproj0 4 C hC hCore a.val a.property
  exact hb

#print axioms same_original_raw_actual_Sobolev_compact_zeroJet_L4_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SOBOLEV_COMPLETION_ALL_K_AT_LEAST_ONE_RETAINS_EXACT_UNIFORM_COMPACT_NATIVE_ZERO_JET_L4_BOUND_BY_SAME_FULL_JET_NORM_VIA_L2_IN_MEASURE_SUBSEQUENCE_FATOU_NO_PREFERRED_POINT_EVALUATIONS_NOT_GLOBAL_TWO_END_EMBEDDING_NOT_PASS"
end SameOriginalSobolevCompactNativeL4


section SameOriginalPhysicalCompactNativeL4

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_actual_weighted_physical_compact_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (B : Set (Completion.Ambient disk)), IsCompact B →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k) (T : ASDAdjoint.CovariantTensor S.bundle degree),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k S.weight a T →
        eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)) 4
            (S.measure.restrict {q : ASDGeometry.Complement S.completion | q.val ∈ B}) ≤ C*ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree B hB
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_Sobolev_compact_zeroJet_L4_bound S hS q0 degree B hB
  refine ⟨C,hC,?_⟩
  intro k hk a T hPhys
  let μB := S.measure.restrict {q : ASDGeometry.Complement S.completion | q.val ∈ B}
  let z := ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint degree k a
  let f := fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)
  have hRead (q : ASDGeometry.Complement S.completion) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q = f q := by
    simp [CovariantWeakSobolev.weightedTensor,f,CFCMetricReadout.originalTensorReadout]
  have hEq : f =ᵐ[S.measure] fun q => S.weight q • z q := by
    filter_upwards [hPhys] with q hq
    exact (hRead q).symm.trans hq
  have hEqB : f =ᵐ[μB] fun q => S.weight q • z q :=
    Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hEq
  have hProd : AEStronglyMeasurable (fun q => S.weight q • z q) μB :=
    (hW.1.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z)).restrict
  have hBound : ∀ᵐ q ∂μB, ‖S.weight q • z q‖ ≤ ‖z q‖ :=
    Filter.Eventually.of_forall fun q => by
      have hφ : ‖S.weight q‖ ≤ 1 := by
        simpa only [Real.norm_eq_abs,abs_of_pos (hW.1.2.1 q).1] using (hW.1.2.1 q).2
      calc
        ‖S.weight q • z q‖ = ‖S.weight q‖*‖z q‖ := norm_smul _ _
        _ ≤ 1*‖z q‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
        _ = _ := one_mul _
  calc
    _ = eLpNorm (fun q => S.weight q • z q) 4 μB := eLpNorm_congr_ae hEqB
    _ ≤ eLpNorm z 4 μB := eLpNorm_mono_ae hProd hBound
    _ ≤ _ := hCb k hk a

#print axioms same_original_raw_actual_weighted_physical_compact_L4_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_WEIGHTED_PHYSICAL_REPRESENTATIVE_ALL_K_AT_LEAST_ONE_HAS_EXACT_UNIFORM_ACTUAL_COMPACT_NATIVE_CFC_L4_BOUND_FROM_SAME_SOURCE_FULL_JET_CLOSURE_AND_ORIGINAL_POSITIVE_WEIGHT_LE_ONE_NO_POINTWISE_EVALUATION_OF_SOBOLEV_CLASS_NOT_GLOBAL_TWO_END_EMBEDDING_NOT_PASS"
end SameOriginalPhysicalCompactNativeL4


section OriginalFourCoordinateFullOperatorL2
universe w
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_model_four_clm_norm_le_sum_basis_values
    (L : Model 4 →L[ℝ] F) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L ((EuclideanSpace.basisFun (Fin 4) ℝ) i)‖ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun i _ => norm_nonneg _))
  intro v
  have he : L v = ∑ i : Fin 4, (b.repr v i) • L (b i) := by
    calc
      L v = L (∑ i : Fin 4, b.repr v i • b i) := congrArg L (b.sum_repr v).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  calc
    ‖L v‖ = ‖∑ i : Fin 4, (b.repr v i) • L (b i)‖ := congrArg norm he
    _ ≤ ∑ i : Fin 4, ‖(b.repr v i) • L (b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖b.repr v i‖*‖L (b i)‖ := by simp only [norm_smul]
    _ ≤ ∑ i : Fin 4, ‖v‖*‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change ‖v i‖ ≤ ‖v‖
      exact PiLp.norm_apply_le v i
    _ = _ := by rw [← Finset.mul_sum,mul_comm]

theorem original_model_four_operator_family_L2_le_sum_basis_values
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (A : P → Model 4 →L[ℝ] F) (hA : AEStronglyMeasurable A μ) :
    eLpNorm A 2 μ ≤ ∑ i : Fin 4,
      eLpNorm (fun q => A q ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) 2 μ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hm (i : Fin 4) : AEStronglyMeasurable (fun q => A q (b i)) μ :=
    (ContinuousLinearMap.apply ℝ F (b i)).continuous.comp_aestronglyMeasurable hA
  have he : (fun q => ∑ i : Fin 4, ‖A q (b i)‖) =
      ∑ i : Fin 4, (fun q => ‖A q (b i)‖) := by funext q; simp
  calc
    _ ≤ eLpNorm (fun q => ∑ i : Fin 4, ‖A q (b i)‖) 2 μ := by
      apply eLpNorm_mono_ae hA
      apply Filter.Eventually.of_forall
      intro q
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))]
      exact original_model_four_clm_norm_le_sum_basis_values (A q)
    _ ≤ ∑ i : Fin 4, eLpNorm (fun q => ‖A q (b i)‖) 2 μ := by
      rw [he]
      exact eLpNorm_sum_le (by norm_num)
    _ = _ := Finset.sum_congr rfl (fun i hi => eLpNorm_norm _ (hm i))

#print axioms original_model_four_clm_norm_le_sum_basis_values
#print axioms original_model_four_operator_family_L2_le_sum_basis_values
end OriginalFourCoordinateFullOperatorL2


section OriginalH1L4FromActualSmoothApproximation
universe w
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem original_L2_eLpNorm_tendsto_from_same_L2_convergence
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (f : ℕ → P → F) (hf : ∀ n, MemLp (f n) 2 μ) (g : P → F) (hg : MemLp g 2 μ)
    (hfg : Tendsto (fun n => eLpNorm (f n-g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr hfg
  have hn := (continuous_enorm.tendsto (hg.toLp g)).comp hL
  have hfun : ((fun a : Lp F 2 μ => ‖a‖ₑ) ∘ (fun n => (hf n).toLp (f n))) =
      (fun n => eLpNorm (f n) 2 μ) := by
    funext n
    exact Lp.enorm_toLp (hf n)
  change Tendsto ((fun a : Lp F 2 μ => ‖a‖ₑ) ∘ (fun n => (hf n).toLp (f n))) atTop
    (𝓝 ‖hg.toLp g‖ₑ) at hn
  rw [hfun,Lp.enorm_toLp] at hn
  exact hn

set_option maxHeartbeats 1500000 in
theorem original_H1_L4_bound_from_same_smooth_compact_approximation :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (f : Model 4 → F) (hf : MemLp f 2 volume)
        (g : Fin 4 → Model 4 → F), (∀ i, MemLp (g i) 2 volume) →
      ∀ (ψ : ℕ → Model 4 → F), (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n)) →
      Tendsto (fun n => eLpNorm (ψ n-f) 2 volume) atTop (𝓝 0) →
      (∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (ψ n) x ((EuclideanSpace.basisFun (Fin 4) ℝ) i)-g i x) 2 volume)
          atTop (𝓝 0)) →
      eLpNorm f 4 volume ≤ C*∑ i : Fin 4, eLpNorm (g i) 2 volume := by
  obtain ⟨C,hC,hCb⟩ := original_four_dimensional_compact_H1_L4_bound (F := F)
  refine ⟨C,hC,?_⟩
  intro f hf g hg ψ hψ hψf hdψ
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let d := fun (n : ℕ) (i : Fin 4) (x : Model 4) => fderiv ℝ (ψ n) x (b i)
  have hψm (n : ℕ) : MemLp (ψ n) 2 volume :=
    (hψ n).1.continuous.memLp_of_hasCompactSupport (hψ n).2
  have hdm (n : ℕ) (i : Fin 4) : MemLp (d n i) 2 volume :=
    (((ContinuousLinearMap.apply ℝ F (b i)).continuous).comp
      ((hψ n).1.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
        ((hψ n).2.fderiv_apply (𝕜 := ℝ) (b i))
  have hn (i : Fin 4) : Tendsto (fun n => eLpNorm (d n i) 2 volume) atTop
      (𝓝 (eLpNorm (g i) 2 volume)) :=
    original_L2_eLpNorm_tendsto_from_same_L2_convergence volume (fun n => d n i)
      (fun n => hdm n i) (g i) (hg i) (hdψ i)
  have hsum : Tendsto (fun n => ∑ i : Fin 4, eLpNorm (d n i) 2 volume) atTop
      (𝓝 (∑ i : Fin 4, eLpNorm (g i) 2 volume)) :=
    tendsto_finset_sum Finset.univ (fun i hi => hn i)
  have hbound (n : ℕ) : eLpNorm (ψ n) 4 volume ≤ C*∑ i : Fin 4, eLpNorm (d n i) 2 volume := by
    apply (hCb (ψ n) (hψ n).1 (hψ n).2).trans
    gcongr
    exact original_model_four_operator_family_L2_le_sum_basis_values volume (fderiv ℝ (ψ n))
      ((hψ n).1.continuous_fderiv (by simp)).aestronglyMeasurable
  have hLf := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' ψ hψm f hf).mpr hψf
  have hcontrol := ((ENNReal.continuous_const_mul hC).tendsto
    (∑ i : Fin 4, eLpNorm (g i) 2 volume)).comp hsum
  have hb := original_L2_limit_retains_regional_Lp_bound_with_convergent_controls volume volume le_rfl 4
    (fun n => (hψm n).toLp (ψ n)) (hf.toLp f) hLf
      (fun n => C*∑ i : Fin 4, eLpNorm (d n i) 2 volume) _ hcontrol (fun n => by
        rw [eLpNorm_congr_ae (hψm n).coeFn_toLp]
        exact hbound n)
  rw [eLpNorm_congr_ae hf.coeFn_toLp] at hb
  exact hb

#print axioms original_L2_eLpNorm_tendsto_from_same_L2_convergence
#print axioms original_H1_L4_bound_from_same_smooth_compact_approximation
end OriginalH1L4FromActualSmoothApproximation

section OriginalDeletedAxisWeakH1L4

set_option maxHeartbeats 1900000 in
theorem original_compact_deleted_axis_weak_H1_L4_bound :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ (split : Model 4 ≃ₗᵢ[ℝ] WithLp 2 ((EuclideanSpace ℝ (Fin 2)) × ℂ)),
      let Z := {x : Model 4 | (WithLp.ofLp (split x)).2 = 0};
      ∀ (K : Set (Model 4)), IsCompact K →
      ∀ (u : Model 4 → C) (g : Fin 4 → Model 4 → C),
      Function.support u ⊆ K → (∀ i, Function.support (g i) ⊆ K) →
      MemLp u 2 volume → (∀ i, MemLp (g i) 2 volume) →
      (∀ (i : Fin 4) (φ : Model 4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Zᶜ →
        Integrable (fun x => inner ℂ (φ x) (g i x)) volume ∧
        Integrable (fun x => inner ℂ (fderiv ℝ φ x ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) (u x)) volume ∧
        (∫ x, inner ℂ (φ x) (g i x)) =
          -(∫ x, inner ℂ (fderiv ℝ φ x ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) (u x))) →
      eLpNorm u 4 volume ≤ A*∑ i : Fin 4, eLpNorm (g i) 2 volume := by
  intro C
  obtain ⟨A,hA,hAb⟩ := original_H1_L4_bound_from_same_smooth_compact_approximation (F := C)
  refine ⟨A,hA,?_⟩
  intro split Z K hK u g huS hgS hu hg hDel
  have hDensity := OriginalAxisASDWeakAdjointDomain.compact_maximal_first_weak_graph_has_deleted_axis_smooth_core
    split Set.univ (fun _ => (1 : ℝ)) isOpen_univ measurable_const continuousOn_const
      (fun _ _ => zero_lt_one) K hK (Set.subset_univ K) u g huS hgS hu hg
        (fun i φ hφ hc hs => by
          simpa only [S4StereographicMetric.basis,EuclideanSpace.basisFun_apply]
            using hDel i φ hφ hc (fun x hx => (hs hx).2))
          (fun _ _ => (0 : C →L[ℝ] C)) (fun _ => (0 : C →L[ℝ] C))
            (fun _ => continuousOn_const) continuousOn_const
  have hOne : (fun _ : Model 4 => ENNReal.ofReal (1 : ℝ)) = (1 : Model 4 → ℝ≥0∞) := by
    funext x
    exact ENNReal.ofReal_one
  rw [hOne,withDensity_one,Measure.restrict_univ] at hDensity
  obtain ⟨L,ψ,hL,hKL,hLU,hZ,huμ,hgμ,hpu,hψ,hψu,hdψ,hPψ⟩ := hDensity
  apply hAb u hu g hg ψ (fun n => ⟨(hψ n).1,(hψ n).2.1⟩) hψu
  intro i
  simpa only [S4StereographicMetric.basis,EuclideanSpace.basisFun_apply] using hdψ i

#print axioms original_compact_deleted_axis_weak_H1_L4_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_PUBLISHED_CODIM2_FIRST_GRAPH_DENSITY_AND_PINNED_GNS_SUPPLY_COMPACT_DELETED_AXIS_WEAK_H1_L4_WITH_ORIGINAL_DIRECTIONAL_DERIVATIVES_ONE_UNIFORM_CONSTANT_NO_FULL_AXIS_SMOOTH_REPRESENTATIVE_ASSUMPTION_NOT_YET_NATIVE_END_INSTANTIATION_OR_GLOBAL_SUM_NOT_PASS"
end OriginalDeletedAxisWeakH1L4


section OriginalActualOffAxisMatrixH1L4

theorem original_integrable_complex_inner_of_same_L2
    {P : Type u} [MeasurableSpace P] {F : Type v} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (μ : Measure P) (f g : P → F)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℂ (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  change inner ℂ ((hf.toLp f) x) ((hg.toLp g) x) = inner ℂ (f x) (g x)
  rw [hx,hy]

set_option maxHeartbeats 1800000 in
theorem original_compact_off_axis_smooth_matrix_H1_L4_bound :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ (split : Model 4 ≃ₗᵢ[ℝ] WithLp 2 ((EuclideanSpace ℝ (Fin 2)) × ℂ)),
      let Z := {x : Model 4 | (WithLp.ofLp (split x)).2 = 0};
      ∀ (K : Set (Model 4)), IsCompact K →
      ∀ (u : Model 4 → C), ContDiffOn ℝ ∞ u Zᶜ → Function.support u ⊆ K →
      MemLp u 2 volume →
      (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) 2 volume) →
      eLpNorm u 4 volume ≤ A*∑ i : Fin 4,
        eLpNorm (fun x => fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) 2 volume := by
  intro C
  obtain ⟨A,hA,hAb⟩ := original_compact_deleted_axis_weak_H1_L4_bound
  refine ⟨A,hA,?_⟩
  intro split Z K hK u hu huS huM hduM
  let T := EuclideanSpace ℝ (Fin 2)
  let normalCLM : Model 4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ T ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ T ℂ)).toContinuousLinearMap
  have hZ : IsClosed Z := isClosed_eq normalCLM.continuous continuous_const
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let g := fun (i : Fin 4) (x : Model 4) => fderiv ℝ u x (b i)
  have htsu : tsupport u ⊆ K := closure_minimal huS hK.isClosed
  have hgS (i : Fin 4) : Function.support (g i) ⊆ K := by
    have h0 : Function.support (g i) ⊆ tsupport (g i) := subset_closure
    exact h0.trans ((tsupport_fderiv_apply_subset ℝ (b i)).trans htsu)
  apply hAb split K hK u g huS hgS huM hduM
  intro i φ hφ hc hs
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdp : MemLp (fun x => fderiv ℝ φ x (b i)) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (b i))
  have hpg := original_integrable_complex_inner_of_same_L2 volume φ (g i) hp (hduM i)
  have hgp := original_integrable_complex_inner_of_same_L2 volume
    (fun x => fderiv ℝ φ x (b i)) u hdp huM
  have hpu := original_integrable_complex_inner_of_same_L2 volume φ u hp huM
  let B : C →L[ℝ] C →L[ℝ] ℂ :=
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := C)).toContinuousLinearMap
  refine ⟨hpg,hgp,?_⟩
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) hgp hpg hpu
      (fun x _ => hφ.differentiable (by simp) x)
      (fun x hx => ((hu x (hs hx)).contDiffAt
        (hZ.isOpen_compl.mem_nhds (hs hx))).differentiableAt (by simp))

#print axioms original_compact_off_axis_smooth_matrix_H1_L4_bound
run_cmd Lean.logInfo "AGY30:COMPACT_MATRIX_VALUED_FUNCTION_SMOOTH_ONLY_OFF_CODIM2_AXIS_WITH_ACTUAL_FIRST_DERIVATIVES_IN_ORIGINAL_L2_HAS_UNIFORM_L4_BOUND_ACTUAL_DELETED_WEAK_IBP_SUPPLIED_WITHOUT_ASSUMED_FULL_AXIS_SMOOTHNESS_NOT_YET_ALL_COVER_TENSOR_RANKS_OR_END_SUM_NOT_PASS"
end OriginalActualOffAxisMatrixH1L4


section OriginalPrescribedDeletedDerivativesH1L4

set_option maxHeartbeats 1600000 in
theorem original_compact_matrix_with_same_deleted_derivatives_H1_L4_bound :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ (split : Model 4 ≃ₗᵢ[ℝ] WithLp 2 ((EuclideanSpace ℝ (Fin 2)) × ℂ)),
      let Z := {x : Model 4 | (WithLp.ofLp (split x)).2 = 0};
      ∀ (K : Set (Model 4)), IsCompact K →
      ∀ (u : Model 4 → C) (g : Fin 4 → Model 4 → C),
      ContDiffOn ℝ ∞ u Zᶜ → Function.support u ⊆ K → (∀ i, Function.support (g i) ⊆ K) →
      MemLp u 2 volume → (∀ i, MemLp (g i) 2 volume) →
      (∀ (i : Fin 4) x, x ∈ Zᶜ → fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) i) = g i x) →
      eLpNorm u 4 volume ≤ A*∑ i : Fin 4, eLpNorm (g i) 2 volume := by
  intro C
  obtain ⟨A,hA,hAb⟩ := original_compact_deleted_axis_weak_H1_L4_bound
  refine ⟨A,hA,?_⟩
  intro split Z K hK u g hu huS hgS huM hgM hDeriv
  let T := EuclideanSpace ℝ (Fin 2)
  let normalCLM : Model 4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ T ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ T ℂ)).toContinuousLinearMap
  have hZ : IsClosed Z := isClosed_eq normalCLM.continuous continuous_const
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  apply hAb split K hK u g huS hgS huM hgM
  intro i φ hφ hc hs
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdp : MemLp (fun x => fderiv ℝ φ x (b i)) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (b i))
  have hpg := original_integrable_complex_inner_of_same_L2 volume φ (g i) hp (hgM i)
  have hgp := original_integrable_complex_inner_of_same_L2 volume
    (fun x => fderiv ℝ φ x (b i)) u hdp huM
  have hpu := original_integrable_complex_inner_of_same_L2 volume φ u hp huM
  have hVal : (fun x => inner ℂ (φ x) (fderiv ℝ u x (b i))) =
      (fun x => inner ℂ (φ x) (g i x)) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hDeriv i x (hs hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left,inner_zero_left]
  have hpg' : Integrable (fun x => inner ℂ (φ x) (fderiv ℝ u x (b i))) volume := by
    rw [hVal]
    exact hpg
  let B : C →L[ℝ] C →L[ℝ] ℂ :=
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := C)).toContinuousLinearMap
  refine ⟨hpg,hgp,?_⟩
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) hgp hpg' hpu
      (fun x _ => hφ.differentiable (by simp) x)
      (fun x hx => ((hu x (hs hx)).contDiffAt
        (hZ.isOpen_compl.mem_nhds (hs hx))).differentiableAt (by simp))
  change (∫ x, inner ℂ (φ x) (fderiv ℝ u x (b i))) =
    -(∫ x, inner ℂ (fderiv ℝ φ x (b i)) (u x)) at hibp
  rw [hVal] at hibp
  exact hibp

def originalRealScalarMatrixIsometry : ℝ →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2 × Fin 2) where
  toLinearMap := {
    toFun := fun r => r • EuclideanSpace.single (0,0) (1 : ℂ)
    map_add' := fun r s => add_smul _ _ _
    map_smul' := fun r s => mul_smul _ _ _ }
  norm_map' := fun r => by simp [norm_smul,EuclideanSpace.norm_single]

theorem originalRealScalarMatrixIsometry_full_value (r : ℝ) :
    originalRealScalarMatrixIsometry r = r • EuclideanSpace.single (0,0) (1 : ℂ) := rfl

set_option maxHeartbeats 2100000 in
theorem original_compact_real_with_same_deleted_derivatives_H1_L4_bound :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ (split : Model 4 ≃ₗᵢ[ℝ] WithLp 2 ((EuclideanSpace ℝ (Fin 2)) × ℂ)),
      let Z := {x : Model 4 | (WithLp.ofLp (split x)).2 = 0};
      ∀ (K : Set (Model 4)), IsCompact K →
      ∀ (u : Model 4 → ℝ) (g : Fin 4 → Model 4 → ℝ),
      ContDiffOn ℝ ∞ u Zᶜ → Function.support u ⊆ K → (∀ i, Function.support (g i) ⊆ K) →
      MemLp u 2 volume → (∀ i, MemLp (g i) 2 volume) →
      (∀ (i : Fin 4) x, x ∈ Zᶜ → fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) i) = g i x) →
      eLpNorm u 4 volume ≤ A*∑ i : Fin 4, eLpNorm (g i) 2 volume := by
  obtain ⟨A,hA,hAb⟩ := original_compact_matrix_with_same_deleted_derivatives_H1_L4_bound
  refine ⟨A,hA,?_⟩
  intro split Z K hK u g hu huS hgS huM hgM hDeriv
  let I := originalRealScalarMatrixIsometry
  let L := I.toContinuousLinearMap
  let T := EuclideanSpace ℝ (Fin 2)
  let normalCLM : Model 4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ T ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ T ℂ)).toContinuousLinearMap
  have hZ : IsClosed Z := isClosed_eq normalCLM.continuous continuous_const
  have hSupport (f : Model 4 → ℝ) : Function.support (fun x => I (f x)) ⊆ Function.support f := by
    intro x hx hn
    apply hx
    change I (f x) = 0
    rw [hn]
    exact I.map_zero
  have hUm : MemLp (fun x => I (u x)) 2 volume := huM.continuousLinearMap_comp L
  have hGm (i : Fin 4) : MemLp (fun x => I (g i x)) 2 volume := (hgM i).continuousLinearMap_comp L
  have heLp (p : ℝ≥0∞) (f : Model 4 → ℝ) (hf : AEStronglyMeasurable f volume) :
      eLpNorm (fun x => I (f x)) p volume = eLpNorm f p volume :=
    eLpNorm_congr_norm_ae (I.continuous.comp_aestronglyMeasurable hf) hf
      (Filter.Eventually.of_forall (fun x => I.norm_map (f x)))
  have hb := hAb split K hK (fun x => I (u x)) (fun i x => I (g i x))
    (L.contDiff.comp_contDiffOn hu) ((hSupport u).trans huS)
      (fun i => (hSupport (g i)).trans (hgS i)) hUm hGm (by
        intro i x hx
        have hdu := ((hu x hx).contDiffAt (hZ.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
        have hd := (L.hasFDerivAt).comp x hdu.hasFDerivAt
        change fderiv ℝ (L ∘ u) x ((EuclideanSpace.basisFun (Fin 4) ℝ) i) = I (g i x)
        rw [hd.fderiv]
        change I (fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) = I (g i x)
        rw [hDeriv i x hx])
  rw [heLp 4 u huM.aestronglyMeasurable] at hb
  have he : (∑ i : Fin 4, eLpNorm (fun x => I (g i x)) 2 volume) =
      ∑ i : Fin 4, eLpNorm (g i) 2 volume :=
    Finset.sum_congr rfl (fun i hi => heLp 2 (g i) (hgM i).aestronglyMeasurable)
  rw [he] at hb
  exact hb

#print axioms original_compact_matrix_with_same_deleted_derivatives_H1_L4_bound
#print axioms originalRealScalarMatrixIsometry_full_value
#print axioms original_compact_real_with_same_deleted_derivatives_H1_L4_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_REAL_COEFFICIENT_DELETED_AXIS_H1_L4_FROM_SAME_COMPACT_L2_VALUES_AND_PRESCRIBED_ACTUAL_OFF_AXIS_DERIVATIVES_VIA_LITERAL_ISOMETRIC_MATRIX_EMBEDDING_NO_AXIS_POINT_DERIVATIVE_ASSUMPTION_NOT_YET_FULL_FINITE_TENSOR_OR_END_SUM_NOT_PASS"
end OriginalPrescribedDeletedDerivativesH1L4


section OriginalActualComplexNormalSplit

def originalActualComplexNormalSplit :
    Model 4 ≃ₗᵢ[ℝ] WithLp 2 (Model 2 × ℂ) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2+2)).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 2 => ℝ))).trans
        (LinearIsometryEquiv.withLpProdCongr (p := 2)
          (LinearIsometryEquiv.refl ℝ (Model 2)) Complex.orthonormalBasisOneI.repr.symm)

theorem originalActualComplexNormalSplit_full_value :
    originalActualComplexNormalSplit =
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2+2)).symm).trans
          (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 2 => ℝ))).trans
            (LinearIsometryEquiv.withLpProdCongr (p := 2)
              (LinearIsometryEquiv.refl ℝ (Model 2)) Complex.orthonormalBasisOneI.repr.symm) := rfl

theorem original_actual_complex_normal_split_normal_value (z : Model 4) :
    (WithLp.ofLp (originalActualComplexNormalSplit z)).2 =
      Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z) := by
  change Complex.orthonormalBasisOneI.repr.symm (originalBaseNormalSplit z).2 = _
  rw [original_base_normal_split_value]

theorem original_actual_complex_normal_split_deleted_axis :
    {z : Model 4 | (WithLp.ofLp (originalActualComplexNormalSplit z)).2 = 0}ᶜ =
      originalModelFourOffAxis := by
  ext z
  change ¬(WithLp.ofLp (originalActualComplexNormalSplit z)).2 = 0 ↔ z ∈ originalModelFourOffAxis
  rw [original_actual_complex_normal_split_normal_value]
  have he : Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z) = 0 ↔
      ASDGeometry.normalProjection z = 0 := by
    constructor
    · intro hz
      apply Complex.orthonormalBasisOneI.repr.symm.injective
      exact hz.trans (map_zero Complex.orthonormalBasisOneI.repr.symm).symm
    · intro hz
      rw [hz,map_zero]
  rw [he]
  exact (original_model_four_off_axis_iff z).symm

theorem original_compact_actual_off_axis_real_H1_L4_bound :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (K : Set (Model 4)), IsCompact K →
      ∀ (u : Model 4 → ℝ) (g : Fin 4 → Model 4 → ℝ),
      ContDiffOn ℝ ∞ u originalModelFourOffAxis →
      Function.support u ⊆ K → (∀ i, Function.support (g i) ⊆ K) →
      MemLp u 2 volume → (∀ i, MemLp (g i) 2 volume) →
      (∀ (i : Fin 4) x, x ∈ originalModelFourOffAxis →
        fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) i) = g i x) →
      eLpNorm u 4 volume ≤ A*∑ i : Fin 4, eLpNorm (g i) 2 volume := by
  obtain ⟨A,hA,hAb⟩ := original_compact_real_with_same_deleted_derivatives_H1_L4_bound
  refine ⟨A,hA,?_⟩
  have h := hAb originalActualComplexNormalSplit
  dsimp only at h
  rw [original_actual_complex_normal_split_deleted_axis] at h
  exact h

#print axioms originalActualComplexNormalSplit_full_value
#print axioms original_actual_complex_normal_split_normal_value
#print axioms original_actual_complex_normal_split_deleted_axis
#print axioms original_compact_actual_off_axis_real_H1_L4_bound
run_cmd Lean.logInfo "AGY30:LITERAL_ORIGINAL_ORDERED_FOUR_COORDINATE_NORMAL_SPLIT_ISOMETRY_HAS_EXACT_ORIGINAL_NORMAL_PROJECTION_KERNEL_AND_SUPPLIES_ACTUAL_OFF_AXIS_REAL_H1_L4_NOT_AN_ABSTRACT_UNSUPPLIED_SPLIT_OR_FULL_AXIS_SMOOTHNESS_ASSUMPTION_NOT_NATIVE_TENSOR_END_SUM_NOT_PASS"
end OriginalActualComplexNormalSplit


section OriginalFiniteNormedDeletedAxisH1L4
universe w

set_option maxHeartbeats 2400000 in
theorem original_compact_actual_off_axis_finite_normed_H1_L4_bound
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (K : Set (Model 4)), IsCompact K →
      ∀ (u : Model 4 → F) (g : Fin 4 → Model 4 → F),
      ContDiffOn ℝ ∞ u originalModelFourOffAxis →
      Function.support u ⊆ K → (∀ i, Function.support (g i) ⊆ K) →
      MemLp u 2 volume → (∀ i, MemLp (g i) 2 volume) →
      (∀ (i : Fin 4) x, x ∈ originalModelFourOffAxis →
        fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) i) = g i x) →
      eLpNorm u 4 volume ≤ C*∑ i : Fin 4, eLpNorm (g i) 2 volume := by
  classical
  let b := Module.finBasis ℝ F
  let I := Fin (Module.finrank ℝ F)
  let L : I → F →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let B := ∑ i : I, ‖b i‖
  let M := ∑ i : I, ENNReal.ofReal ‖L i‖
  have hM : M ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i hi => ENNReal.ofReal_ne_top)
  have hbB (i : I) : ‖b i‖ ≤ B :=
    Finset.single_le_sum (fun j hj => norm_nonneg (b j)) (Finset.mem_univ i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i hi => norm_nonneg (b i))
  obtain ⟨A,hA,hAb⟩ := original_compact_actual_off_axis_real_H1_L4_bound
  refine ⟨ENNReal.ofReal B*(A*M),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA hM),?_⟩
  intro K hK u g hu huS hgS huM hgM hDeriv
  let N := ∑ j : Fin 4, eLpNorm (g j) 2 volume
  have hSupport (f : Model 4 → F) (i : I) :
      Function.support (fun x => L i (f x)) ⊆ Function.support f := by
    intro x hx hn
    apply hx
    change L i (f x) = 0
    rw [hn,map_zero]
  have hScalar (i : I) : eLpNorm (fun x => L i (u x)) 4 volume ≤
      A*(ENNReal.ofReal ‖L i‖*N) := by
    have hNative := hAb K hK (fun x => L i (u x)) (fun j x => L i (g j x))
      ((L i).contDiff.comp_contDiffOn hu) ((hSupport u i).trans huS)
        (fun j => (hSupport (g j) i).trans (hgS j)) (huM.continuousLinearMap_comp (L i))
          (fun j => (hgM j).continuousLinearMap_comp (L i)) (by
            intro j x hx
            have hdu := ((hu x hx).contDiffAt (original_model_four_off_axis_isOpen.mem_nhds hx)).differentiableAt (by simp)
            have hd := ((L i).hasFDerivAt).comp x hdu.hasFDerivAt
            change fderiv ℝ (L i ∘ u) x ((EuclideanSpace.basisFun (Fin 4) ℝ) j) = L i (g j x)
            rw [hd.fderiv]
            change L i (fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) = L i (g j x)
            rw [hDeriv j x hx])
    apply hNative.trans
    gcongr
    calc
      _ ≤ ∑ j : Fin 4, ENNReal.ofReal ‖L i‖*eLpNorm (g j) 2 volume := by
        apply Finset.sum_le_sum
        intro j hj
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((hgM j).continuousLinearMap_comp (L i)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => (L i).le_opNorm (g j x)) 2
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hPoint (x : Model 4) : ‖u x‖ ≤ B*∑ i : I, ‖L i (u x)‖ := by
    have he : u x = ∑ i : I, (L i (u x)) • b i := by
      exact (b.sum_repr (u x)).symm
    calc
      _ = ‖∑ i : I, (L i (u x)) • b i‖ := congrArg norm he
      _ ≤ ∑ i : I, ‖(L i (u x)) • b i‖ := norm_sum_le _ _
      _ = ∑ i : I, ‖L i (u x)‖*‖b i‖ := by simp only [norm_smul]
      _ ≤ ∑ i : I, ‖L i (u x)‖*B := by
        exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hbB i) (norm_nonneg _))
      _ = _ := by rw [← Finset.sum_mul,mul_comm]
  let v := fun x => ∑ i : I, ‖L i (u x)‖
  have hv (x : Model 4) : 0 ≤ v x := Finset.sum_nonneg (fun i hi => norm_nonneg _)
  have hpoint : ∀ᵐ x ∂volume, ‖u x‖ ≤ B*‖v x‖ := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hv x)]
    change ‖u x‖ ≤ B*∑ i : I, ‖L i (u x)‖
    exact hPoint x
  have hvs : eLpNorm v 4 volume ≤ ∑ i : I, eLpNorm (fun x => L i (u x)) 4 volume := by
    have he : v = ∑ i : I, (fun x => ‖L i (u x)‖) := by funext x; simp [v]
    rw [he]
    exact (eLpNorm_sum_le (by norm_num)).trans_eq (Finset.sum_congr rfl
      (fun i hi => eLpNorm_norm _ (huM.continuousLinearMap_comp (L i)).aestronglyMeasurable))
  have hsum : (∑ i : I, eLpNorm (fun x => L i (u x)) 4 volume) ≤ (A*M)*N := by
    calc
      _ ≤ ∑ i : I, A*(ENNReal.ofReal ‖L i‖*N) := Finset.sum_le_sum (fun i hi => hScalar i)
      _ = A*((∑ i : I, ENNReal.ofReal ‖L i‖)*N) := by rw [← Finset.mul_sum,← Finset.sum_mul]
      _ = _ := (mul_assoc _ _ _).symm
  calc
    _ ≤ ENNReal.ofReal B*eLpNorm v 4 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul huM.aestronglyMeasurable hpoint 4
    _ ≤ ENNReal.ofReal B*((A*M)*N) := by gcongr; exact hvs.trans hsum
    _ = _ := (mul_assoc _ _ _).symm

#print axioms original_compact_actual_off_axis_finite_normed_H1_L4_bound
run_cmd Lean.logInfo "AGY30:EVERY_ORIGINAL_FINITE_DIMENSIONAL_REAL_NORMED_CODOMAIN_HAS_ACTUAL_DELETED_AXIS_H1_L4_WITH_SAME_ORIGINAL_NORM_VIA_ARBITRARY_CONTINUOUS_FINITE_BASIS_COORDINATES_NO_INNER_PRODUCT_OR_REPLACEMENT_TENSOR_NORM_ASSUMPTION_NOT_YET_ACTUAL_COVER_RECOVERY_OR_GLOBAL_END_SUM_NOT_PASS"
end OriginalFiniteNormedDeletedAxisH1L4


section OriginalCompactPointwiseCutoffRecovery
universe w z
variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type z} [NormedAddCommGroup W] [NormedSpace ℝ W]

attribute [local instance] originalGenericRecoveryValueOpGroup originalGenericRecoveryValueOpSpace
  originalGenericRecoveryOuterOpGroup originalGenericRecoveryOuterOpSpace

set_option maxHeartbeats 1200000 in
theorem original_compact_same_recovery_pointwise_cutoff_fderiv_bound
    (K : Set (Model 4)) (hK : IsCompact K)
    (R : Model 4 → (W × V) →L[ℝ] Model 4 →L[ℝ] V) (hR : ContinuousOn R K)
    (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Model 4 → V) (J : Model 4 → W) (x : Model 4),
      x ∈ K → DifferentiableAt ℝ F x → fderiv ℝ F x = R x (J x,F x) →
      ‖fderiv ℝ (fun y => χ y • F y) x‖ ≤ C*(‖F x‖+‖J x‖) := by
  obtain ⟨b0,hb0⟩ := hK.bddAbove_image hχ.continuous.norm.continuousOn
  obtain ⟨b1,hb1⟩ := hK.bddAbove_image (hχ.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨bR,hbR⟩ := hK.bddAbove_image hR.norm
  let A := max b0 0+1
  let D := max b1 0+1
  let M := max bR 0+1
  have hA : 0 < A := by dsimp only [A];positivity
  have hD : 0 < D := by dsimp only [D];positivity
  have hM : 0 < M := by dsimp only [M];positivity
  refine ⟨A*M+D,add_pos (mul_pos hA hM) hD,?_⟩
  intro F J x hx hDiff hEq
  have hAx : ‖χ x‖ ≤ A :=
    (hb0 ⟨x,hx,rfl⟩).trans ((le_max_left b0 0).trans (by dsimp only [A];linarith))
  have hDx : ‖fderiv ℝ χ x‖ ≤ D :=
    (hb1 ⟨x,hx,rfl⟩).trans ((le_max_left b1 0).trans (by dsimp only [D];linarith))
  have hMx : ‖R x‖ ≤ M :=
    (hbR ⟨x,hx,rfl⟩).trans ((le_max_left bR 0).trans (by dsimp only [M];linarith))
  have hp : ‖(J x,F x)‖ ≤ ‖J x‖+‖F x‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hdF : ‖fderiv ℝ F x‖ ≤ M*(‖J x‖+‖F x‖) := by
    calc
      _ = ‖R x (J x,F x)‖ := congrArg norm hEq
      _ ≤ ‖R x‖*‖(J x,F x)‖ := (R x).le_opNorm _
      _ ≤ M*(‖J x‖+‖F x‖) := mul_le_mul hMx hp (norm_nonneg _) hM.le
  rw [fderiv_fun_smul (hχ.differentiable (by simp) x) hDiff]
  calc
    _ ≤ ‖χ x • fderiv ℝ F x‖+‖(fderiv ℝ χ x).smulRight (F x)‖ := norm_add_le _ _
    _ = ‖χ x‖*‖fderiv ℝ F x‖+‖fderiv ℝ χ x‖*‖F x‖ := by
      rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ A*(M*(‖J x‖+‖F x‖))+D*‖F x‖ :=
      add_le_add (mul_le_mul hAx hdF (norm_nonneg _) hA.le)
        (mul_le_mul_of_nonneg_right hDx (norm_nonneg _))
    _ ≤ (A*M+D)*(‖F x‖+‖J x‖) := by nlinarith [mul_nonneg hD.le (norm_nonneg (J x))]

#print axioms original_compact_same_recovery_pointwise_cutoff_fderiv_bound
run_cmd Lean.logInfo "AGY30:FIXED_COMPACT_SMOOTH_RECOVERY_CHOOSES_UNIFORM_CUTOFF_DERIVATIVE_CONSTANT_BEFORE_FIELDS_BUT_REQUIRES_DIFFERENTIABILITY_AND_ACTUAL_RECOVERY_VALUE_ONLY_AT_THE_POINT_NOT_AT_SINGULAR_AXIS_NOT_YET_OFF_AXIS_H1_L4_CONNECTION_NOT_PASS"
end OriginalCompactPointwiseCutoffRecovery


section OriginalActualOffAxisCoverCutoffH1L4

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
theorem original_actual_off_axis_cover_cutoff_L4_by_same_first_jets
    (p : ℕ) (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F (U ∩ originalModelFourOffAxis) →
      MemLp F 2 (volume.restrict (tsupport χ)) →
      MemLp (originalCoverCovariantTensorStep p F B Γ) 2 (volume.restrict (tsupport χ)) →
      eLpNorm (fun z => χ z • F z) 4 volume ≤ C *
        (eLpNorm F 2 (volume.restrict (tsupport χ)) +
         eLpNorm (originalCoverCovariantTensorStep p F B Γ) 2 (volume.restrict (tsupport χ))) := by
  let R := fun x => originalCoverTensorDerivativeRecovery p (B x) (Γ x)
  have hR : ContinuousOn R (tsupport χ) :=
    (original_cover_tensor_derivative_recovery_smooth p U B Γ hB hΓ).continuousOn.mono hs
  obtain ⟨L,hL,hLb⟩ := original_compact_same_recovery_pointwise_cutoff_fderiv_bound
    (tsupport χ) hc R hR χ hχ
  obtain ⟨D,hD,hDb⟩ := original_compact_actual_off_axis_finite_normed_H1_L4_bound (F := OriginalCoverTensorSpace p)
  obtain ⟨a0,ha0⟩ := hc.bddAbove_image hχ.continuous.norm.continuousOn
  let A := max a0 0+1
  have hA : 0 < A := by dsimp only [A];positivity
  have hAb (x : Model 4) (hx : x ∈ tsupport χ) : ‖χ x‖ ≤ A :=
    (ha0 ⟨x,hx,rfl⟩).trans ((le_max_left a0 0).trans (by dsimp only [A];linarith))
  refine ⟨D*(4*ENNReal.ofReal L),ENNReal.mul_ne_top hD
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),?_⟩
  intro F hF hF2 hStep2
  let G := fun z => χ z • F z
  have hGs : ContDiffOn ℝ ∞ G originalModelFourOffAxis :=
    original_model_four_supported_scalar_product_smooth_off_axis U hU χ hχ hs F hF
  have hGm : AEStronglyMeasurable G volume :=
    original_model_four_off_axis_continuous_aestronglyMeasurable (fun _ => OriginalCoverTensorSpace p)
      hGs.continuousOn
  have hGsupport : Function.support G ⊆ tsupport χ := by
    have h0 : Function.support G ⊆ tsupport G := subset_closure
    exact h0.trans (tsupport_smul_subset_left χ F)
  have hGnorm : eLpNorm G 2 volume ≤ ENNReal.ofReal A*eLpNorm F 2 (volume.restrict (tsupport χ)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hGm hGsupport]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hGm.restrict _ 2
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    change ‖χ x • F x‖ ≤ A*‖F x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hAb x hx) (norm_nonneg _)
  have hG2 : MemLp G 2 volume := hGnorm.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF2.eLpNorm_lt_top)
  have hdfm : AEStronglyMeasurable (fderiv ℝ G) volume :=
    original_model_four_off_axis_continuous_aestronglyMeasurable
      (fun _ => Model 4 →L[ℝ] OriginalCoverTensorSpace p)
        (hGs.fderiv_of_isOpen (m := ∞) original_model_four_off_axis_isOpen (by simp)).continuousOn
  let V := OriginalCoverJetSpace p
  let f := originalCoverCovariantTensorJetFamily p F B Γ
  have hfm (j : Fin 2) : AEStronglyMeasurable (f j.val) (volume.restrict (tsupport χ)) := by
    fin_cases j
    · exact hF2.aestronglyMeasurable
    · exact hStep2.aestronglyMeasurable
  have hb : ∀ᵐ x ∂volume.restrict (tsupport χ),
      ‖fderiv ℝ G x‖ ≤ L*∑ j : Fin 2, ‖f j.val x‖ := by
    have hoff : ∀ᵐ x ∂volume.restrict (tsupport χ), x ∈ originalModelFourOffAxis :=
      Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) original_model_four_off_axis_ae
    filter_upwards [ae_restrict_mem hc.measurableSet,hoff] with x hx hxo
    have hDiff := ((hF x ⟨hs hx,hxo⟩).contDiffAt
      ((hU.inter original_model_four_off_axis_isOpen).mem_nhds ⟨hs hx,hxo⟩)).differentiableAt (by simp)
    have hb0 := hLb F (originalCoverCovariantTensorStep p F B Γ) x hx hDiff
      (original_cover_tensor_derivative_recovery_step_value p F B Γ x)
    simpa only [Fin.sum_univ_two,f,originalCoverCovariantTensorJetFamily,CovariantSobolev.tensorRank] using hb0
  have hL2 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 1 f hfm (fderiv ℝ G) hdfm.restrict L hb
  have hdfsupport : Function.support (fderiv ℝ G) ⊆ tsupport χ := by
    have h0 : Function.support (fderiv ℝ G) ⊆ tsupport (fderiv ℝ G) := subset_closure
    exact h0.trans ((tsupport_fderiv_subset ℝ).trans (tsupport_smul_subset_left χ F))
  have hdfbound : eLpNorm (fderiv ℝ G) 2 volume ≤ ENNReal.ofReal L*
      (eLpNorm F 2 (volume.restrict (tsupport χ))+
        eLpNorm (originalCoverCovariantTensorStep p F B Γ) 2 (volume.restrict (tsupport χ))) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hdfm hdfsupport]
    have h := hL2
    change eLpNorm (fderiv ℝ G) 2 (volume.restrict (tsupport χ)) ≤
      ENNReal.ofReal L*∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) at h
    rw [Fin.sum_univ_two] at h
    exact h
  have hdf2 : MemLp (fderiv ℝ G) 2 volume := hdfbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hF2.eLpNorm_lt_top,hStep2.eLpNorm_lt_top⟩))
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let g := fun (i : Fin 4) (x : Model 4) => fderiv ℝ G x (b i)
  have hgm (i : Fin 4) : MemLp (g i) 2 volume :=
    hdf2.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (OriginalCoverTensorSpace p) (b i))
  have hgsupport (i : Fin 4) : Function.support (g i) ⊆ tsupport χ := by
    have h0 : Function.support (g i) ⊆ tsupport (g i) := subset_closure
    exact h0.trans ((tsupport_fderiv_apply_subset ℝ (b i)).trans (tsupport_smul_subset_left χ F))
  have hj (i : Fin 4) : eLpNorm (g i) 2 volume ≤ eLpNorm (fderiv ℝ G) 2 volume := by
    apply eLpNorm_mono_ae (hgm i).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖fderiv ℝ G x (b i)‖ ≤ ‖fderiv ℝ G x‖
      have h := (fderiv ℝ G x).le_opNorm (b i)
      rw [(EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i,mul_one] at h
      exact h)
  have hsum : (∑ i : Fin 4, eLpNorm (g i) 2 volume) ≤ 4*eLpNorm (fderiv ℝ G) 2 volume := by
    calc
      _ ≤ ∑ _i : Fin 4, eLpNorm (fderiv ℝ G) 2 volume := Finset.sum_le_sum (fun i hi => hj i)
      _ = _ := by simp
  have hsobo := hDb (tsupport χ) hc G g hGs hGsupport hgsupport hG2 hgm (fun i x hx => rfl)
  calc
    _ ≤ D*∑ i : Fin 4, eLpNorm (g i) 2 volume := hsobo
    _ ≤ D*(4*eLpNorm (fderiv ℝ G) 2 volume) := by gcongr
    _ ≤ D*(4*(ENNReal.ofReal L*(eLpNorm F 2 (volume.restrict (tsupport χ))+
        eLpNorm (originalCoverCovariantTensorStep p F B Γ) 2 (volume.restrict (tsupport χ))))) := by gcongr
    _ = _ := by rw [mul_assoc,mul_assoc]

#print axioms original_actual_off_axis_cover_cutoff_L4_by_same_first_jets
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_ALL_RANK_COVER_CUTOFF_L4_FROM_SAME_ZERO_FIRST_COVARIANT_JET_REGIONAL_L2_WITH_ONLY_DELETED_AXIS_SMOOTHNESS_ORIGINAL_OPERATOR_NORMS_AND_NULL_AXIS_RETAINED_NO_ASSUMED_FULL_AXIS_SMOOTH_TIME_PULLBACK_NOT_YET_NATIVE_END_REGIONAL_SUM_NOT_PASS"
end OriginalActualOffAxisCoverCutoffH1L4


section SameOriginalOffAxisCutoffRegionalNativeH1L4

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_off_axis_cutoff_L4_by_regional_native_first_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q0 : ASDGeometry.Complement S.completion)
      (degree : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω) →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, MemLp (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
              2 (S.measure.restrict Ω)) →
      ∀ (F : Model 4 → OriginalCoverTensorSpace degree),
      ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin degree → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
      eLpNorm (fun z => χ z • F z) 4 volume ≤ C * ∑ j : Fin 2,
        eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
              S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
                2 (S.measure.restrict Ω) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q0 degree χ hχ hc hs
  let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hU : IsOpen U := (S.atlas.charts s).uniformizing_open
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families_off_axis S hS s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  obtain ⟨L,hL,hLb⟩ := original_actual_off_axis_cover_cutoff_L4_by_same_first_jets
    degree U hU B Γ hB.1 hΓ χ hχ hc hs
  have hex (j : Fin 2) := same_original_raw_off_axis_cover_tensor_eLpNorm_by_regional_native_CFC_norm
    S hS s q0 (CovariantSobolev.tensorRank degree j.val) (tsupport χ) hc hs
  choose M hM hMb using hex
  let Mt := ∑ j : Fin 2, ENNReal.ofReal (M j)
  have hMt : Mt ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => ENNReal.ofReal_ne_top)
  refine ⟨L*Mt,ENNReal.mul_ne_top hL hMt,?_⟩
  intro Ω hΩ hFoot T hT hNative F hFs hF
  let f := originalCoverCovariantTensorJetFamily degree F B Γ
  obtain ⟨hfs,hfr⟩ := hfamily degree T hT F hFs hF
  let N := fun j : Fin 2 => eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2 (S.measure.restrict Ω)
  have hj (j : Fin 2) : eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) ≤ Mt*N j := by
    have h := hMb j Ω hΩ hFoot
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j.val) (hNative j).aestronglyMeasurable (f j.val)
          (hfs j.val) (hfr j.val)
    have hMj : ENNReal.ofReal (M j) ≤ Mt :=
      Finset.single_le_sum (fun i _ => (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (M i) from zero_le))
        (Finset.mem_univ j)
    exact h.trans (by gcongr)
  have hL2 (j : Fin 2) : MemLp (f j.val) 2 (volume.restrict (tsupport χ)) :=
    (hj j).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hMt) (hNative j).eLpNorm_lt_top)
  have hF2 : MemLp F 2 (volume.restrict (tsupport χ)) := hL2 (0 : Fin 2)
  have hStep2 : MemLp (originalCoverCovariantTensorStep degree F B Γ) 2
      (volume.restrict (tsupport χ)) := hL2 (1 : Fin 2)
  have hFs' : ContDiffOn ℝ ∞ F (U ∩ originalModelFourOffAxis) := by
    rw [← original_cover_off_axis_is_intersection]
    exact hFs
  have hsum : (∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) ≤ Mt*∑ j : Fin 2, N j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hj j)
  calc
    _ ≤ L*∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) := by
      simpa only [Fin.sum_univ_two,f,originalCoverCovariantTensorJetFamily,
        CovariantSobolev.tensorRank] using hLb F hFs' hF2 hStep2
    _ ≤ L*(Mt*∑ j : Fin 2, N j) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

#print axioms same_original_raw_off_axis_cutoff_L4_by_regional_native_first_jet_norm
run_cmd Lean.logInfo "AGY30:ACTUAL_OFF_AXIS_ONLY_SMOOTH_COVER_CUTOFF_L4_CONTROLLED_BY_SAME_NATIVE_ZERO_FIRST_COVARIANT_JET_SCALAR_NORMS_ON_MEASURABLE_REGION_CONTAINING_SUPPORT_FOOTPRINT_CONSTANT_BEFORE_REGION_TENSOR_LIFT_NATIVE_SCALAR_MEMLP_SUPPLIES_REQUIRED_L2_NO_FULL_AXIS_SMOOTHNESS_NOT_NATIVE_L4_TRANSPORT_OR_GLOBAL_END_SUM_NOT_PASS"
end SameOriginalOffAxisCutoffRegionalNativeH1L4

section SameOriginalRegionalNativeScalarNormL4FromCover

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2800000 in
theorem same_original_raw_regional_native_scalar_norm_L4_le_off_axis_cutoff_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      Ω ⊆ (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q).target →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω → χ z.val = 1) →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (F : Model 4 → OriginalCoverTensorSpace p),
      AEStronglyMeasurable (fun y => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric y ASDDomains.coefficientBasis (T y)‖) (S.measure.restrict Ω) →
      AEStronglyMeasurable (fun z => χ z • F z) volume →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
      eLpNorm (fun y => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric y ASDDomains.coefficientBasis (T y)‖) 4
          (S.measure.restrict Ω) ≤ C * eLpNorm (fun z => χ z • F z) 4 volume := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  classical
  intro s q p χ hc hs
  let Q := tsupport χ
  have hQD : Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.metricData.normalCharts s) := by
    simpa only [hS.atlasReduction.1 s] using hs
  have hupper := original_same_native_integral_le_compact_cover_integral S.completion ν hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume s q Q hc hQD
  rw [← hS.atlasReduction.1 s] at hupper
  obtain ⟨A,hA,hAb⟩ := hupper
  obtain ⟨B,hB,hBb⟩ := same_original_raw_native_CFC_norm_le_cover_norm_on_compact S hS s p Q hc
  let C := ENNReal.ofReal A * ENNReal.ofReal B ^ 4
  have hBp : ENNReal.ofReal B ^ 4 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBp
  refine ⟨C ^ (1/4 : ℝ),ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,?_⟩
  intro Ω hΩ hΩtarget hplateau T F hT hcut hF
  let R := fun y => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric y ASDDomains.coefficientBasis (T y)
  let G := fun z => χ z • F z
  let N := Ω.indicator (fun y => ENNReal.ofReal (‖R y‖^4))
  have hN : AEMeasurable N S.measure := by
    change AEMeasurable (Ω.indicator (fun y => ENNReal.ofReal (‖R y‖^4))) S.measure
    apply (aemeasurable_indicator_iff hΩ).2
    exact (hT.aemeasurable.pow_const 4).ennreal_ofReal
  let f : Model 4 → ℝ≥0∞ := fun z =>
    if hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
    then N (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩) else 0
  have hf (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) :
      f z.val = N (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) := by
    simp only [f,dif_pos z.property]
  have hsupport (z : Model 4)
      (hzU : z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
      (hzQ : z ∉ Q) : f z = 0 := by
    by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
    · have hnot : ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ ∉ Ω := by
        intro hmem
        have hone := hplateau ⟨z,hz⟩ hmem
        have hn : χ z ≠ 0 := by rw [hone];exact one_ne_zero
        exact hzQ (subset_closure hn)
      simp only [f,dif_pos hz,N,Set.indicator_of_notMem hnot]
    · simp only [f,dif_neg hz]
  have hpoint (z : Model 4) (hzQ : z ∈ Q) :
      f z ≤ ENNReal.ofReal B ^ 4 * ENNReal.ofReal (‖G z‖^4) := by
    by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
    · by_cases hm : ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ ∈ Ω
      · have hone := hplateau ⟨z,hz⟩ hm
        have hnorm : ‖R (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩)‖ ≤ B*‖G z‖ := by
          simpa only [G,hone,one_smul] using hBb T F hF ⟨z,hz⟩ hzQ
        have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
        simp only [f,dif_pos hz,N,Set.indicator_of_mem hm]
        apply (ENNReal.ofReal_le_ofReal hp).trans_eq
        rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hB.le 4),ENNReal.ofReal_pow hB.le]
      · simp only [f,dif_pos hz,N,Set.indicator_of_notMem hm,zero_le]
    · simp only [f,dif_neg hz,zero_le]
  have hi : (∫⁻ y in Ω, ENNReal.ofReal (‖R y‖^4) ∂S.measure) =
      ∫⁻ y in (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q).target,
        N y ∂S.measure := by
    change _ = ∫⁻ y in _, Ω.indicator (fun y => ENNReal.ofReal (‖R y‖^4)) y ∂S.measure
    rw [lintegral_indicator hΩ,Measure.restrict_restrict hΩ,Set.inter_eq_left.mpr hΩtarget]
  have hb : (∫⁻ y in Ω, ENNReal.ofReal (‖R y‖^4) ∂S.measure) ≤ C * eLpNorm G 4 volume ^ 4 := by
    calc
      _ = ∫⁻ y in (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q).target,
          N y ∂S.measure := hi
      _ ≤ ENNReal.ofReal A * (∫⁻ z in Q, f z) := hAb N hN f hf hsupport
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B ^ 4 * (∫⁻ z in Q, ENNReal.ofReal (‖G z‖^4))) := by
        gcongr
        exact (setLIntegral_mono' hc.measurableSet hpoint).trans_eq
          (lintegral_const_mul' _ _ hBp)
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B ^ 4 * (∫⁻ z, ENNReal.ofReal (‖G z‖^4))) := by
        gcongr
        exact Measure.restrict_le_self
      _ = _ := by
        rw [original_lintegral_norm_fourth_eq_eLpNorm_fourth volume G hcut]
        exact (mul_assoc _ _ _).symm
  apply original_fourth_moment_bound_controls_same_L4_norm (S.measure.restrict Ω)
    (fun y => ‖R y‖) hT C (eLpNorm G 4 volume)
  simpa only [norm_norm] using hb

#print axioms same_original_raw_regional_native_scalar_norm_L4_le_off_axis_cutoff_L4
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_SCALAR_CFC_NORM_L4_ON_REGION_HAS_FINITE_GEOMETRIC_BOUND_BY_SAME_OFF_AXIS_CUTOFF_L4_USING_LITERAL_ORIGINAL_METRIC_VOLUME_AND_EVERY_PREIMAGE_PLATEAU_ONLY_REGION_RESTRICTED_SCALAR_NORM_AES_NO_INVENTED_GLOBAL_VECTOR_AES_NO_CHANGED_DENSITY_OR_NORM_NOT_NATIVE_END_SUM_OR_SCALAR_INVERSE_NOT_PASS"
end SameOriginalRegionalNativeScalarNormL4FromCover

section SameOriginalActualAxisRegionNativeH1L4

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
theorem same_original_raw_actual_axis_region_L4_by_same_regional_native_H1
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q0 : ASDGeometry.Complement S.completion)
      (degree : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (Ω0 Ω1 : Set (ASDGeometry.Complement S.completion)),
        MeasurableSet Ω0 → MeasurableSet Ω1 → Ω0 ⊆ Ω1 →
      Ω0 ⊆ (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q0).target →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω0 → χ z.val = 1) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω1) →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, MemLp (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
              2 (S.measure.restrict Ω1)) →
      eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)‖) 4 (S.measure.restrict Ω0) ≤ C*∑ j : Fin 2,
        eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
              S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
                2 (S.measure.restrict Ω1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q0 degree χ hχ hc hs
  obtain ⟨A,hA,hAb⟩ := same_original_raw_regional_native_scalar_norm_L4_le_off_axis_cutoff_L4
    S hS s q0 degree χ hc hs
  obtain ⟨B,hB,hBb⟩ := same_original_raw_off_axis_cutoff_L4_by_regional_native_first_jet_norm
    S hS s q0 degree χ hχ hc hs
  refine ⟨A*B,ENNReal.mul_ne_top hA hB,?_⟩
  intro Ω0 Ω1 hΩ0 hΩ1 h01 htarget hplateau hFoot T hT hNative
  let F := originalActualOffAxisCoverTensor S.bundle S.adjoint (S.atlas.charts s) degree T
  have hF := original_actual_off_axis_cover_tensor_full_value S.bundle S.adjoint (S.atlas.charts s) degree T
  have hFs := original_actual_off_axis_cover_tensor_is_smooth S.bundle S.adjoint
    (ne_of_gt hS.metric.1) (S.atlas.charts s) degree T hT
  have hNorm0 : AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)‖) (S.measure.restrict Ω0) := by
    have h0 := (hNative (0 : Fin 2)).aestronglyMeasurable
    change AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)‖) (S.measure.restrict Ω1) at h0
    exact h0.mono_measure (Measure.restrict_mono_set S.measure h01)
  have hFsi : ContDiffOn ℝ ∞ F
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart ∩ originalModelFourOffAxis) := by
    rw [← original_cover_off_axis_is_intersection]
    exact hFs
  have hGs := original_model_four_supported_scalar_product_smooth_off_axis
    (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
      (S.atlas.charts s).uniformizing_open χ hχ hs F hFsi
  have hcut : AEStronglyMeasurable (fun z => χ z • F z) volume :=
    original_model_four_off_axis_continuous_aestronglyMeasurable (fun _ => OriginalCoverTensorSpace degree)
      hGs.continuousOn
  have hFirst := hAb Ω0 hΩ0 htarget hplateau T F hNorm0 hcut hF
  have hSecond := hBb Ω1 hΩ1 hFoot T hT hNative F hFs hF
  calc
    _ ≤ A*eLpNorm (fun z => χ z • F z) 4 volume := hFirst
    _ ≤ A*(B*∑ j : Fin 2, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
              2 (S.measure.restrict Ω1)) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

#print axioms same_original_raw_actual_axis_region_L4_by_same_regional_native_H1
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_NATIVE_AXIS_REGION_H1_L4_FROM_SAME_REGIONAL_ZERO_FIRST_NATIVE_CFC_JETS_ACTUAL_OFF_AXIS_LIFT_VALUES_SMOOTHNESS_AES_AND_ORIGINAL_METRIC_VOLUME_SUPPLIED_NO_ADDED_FULL_AXIS_LIFT_SMOOTHNESS_VECTOR_AES_OR_NATIVE_EMBEDDING_ASSUMPTION_NOT_COMPACT_END_FINITE_COVER_OR_GLOBAL_SUM_NOT_PASS"
end SameOriginalActualAxisRegionNativeH1L4


end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
