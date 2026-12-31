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
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientDeletedAxisH1L4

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

section SameOriginalNativeRegionalH1L4On

abbrev OriginalNativeRegionalH1L4BoundOn
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree : ℕ) (Ω1 Ω0 : Set (ASDGeometry.Complement S.completion)) (C : ℝ≥0∞), Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree Ω1 Ω0 C
  exact ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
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
              2 (S.measure.restrict Ω1)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_axis_point_inside_open_has_regional_native_H1_L4_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ) (s : Completion.Surface disk)
      (W : Set (Completion.Ambient disk)), IsOpen W → Completion.surfaceMap disk s ∈ W →
    ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ V ⊆ W ∧ C ≠ ⊤ ∧
      OriginalNativeRegionalH1L4BoundOn S degree
        {q : ASDGeometry.Complement S.completion | q.val ∈ W}
        {q : ASDGeometry.Complement S.completion | q.val ∈ V} C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree s W hW hxW
  obtain ⟨χ,V,hχ,hc,hs,hFoot,hV,hx,hVW,hVtarget,hplateau⟩ :=
    original_axis_every_preimage_cutoff_inside_ambient_open S.completion ν
      (S.atlas.charts s).chart (Completion.surfaceMap disk s) (S.atlas.covers_surface s) ⟨s,rfl⟩ W hW hxW
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_axis_region_L4_by_same_regional_native_H1
    S hS s q0 degree χ hχ hc hs
  let Ω0 : Set (ASDGeometry.Complement S.completion) := {q | q.val ∈ V}
  let Ω1 : Set (ASDGeometry.Complement S.completion) := {q | q.val ∈ W}
  have hΩ0 : IsOpen Ω0 := hV.preimage continuous_subtype_val
  have hΩ1 : IsOpen Ω1 := hW.preimage continuous_subtype_val
  have htarget : Ω0 ⊆ (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q0).target := by
    rw [original_complement_adapted_chart_target]
    exact fun q hq => hVtarget hq
  refine ⟨V,C,hV,hx,hVW,hC,?_⟩
  intro T hT hNative
  exact hCb Ω0 Ω1 hΩ0.measurableSet hΩ1.measurableSet (fun q hq => hVW hq)
    htarget hplateau (fun z hz => hFoot z.val hz) T hT hNative

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_regular_point_inside_open_has_regional_native_H1_L4_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree : ℕ) (a : ASDGeometry.Complement S.completion)
      (W : Set (Completion.Ambient disk)), IsOpen W → a.val ∈ W →
    ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      IsOpen V ∧ a.val ∈ V ∧ V ⊆ W ∧ C ≠ ⊤ ∧
      OriginalNativeRegionalH1L4BoundOn S degree
        {q : ASDGeometry.Complement S.completion | q.val ∈ W}
        {q : ASDGeometry.Complement S.completion | q.val ∈ V} C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro degree a W hW haW
  let Ω1 : Set (ASDGeometry.Complement S.completion) := {q | q.val ∈ W}
  have hΩ1 : IsOpen Ω1 := hW.preimage continuous_subtype_val
  obtain ⟨χ,V,hχ,hc,hs,hFoot,hV,ha,hVΩ,hVsource,hplateau⟩ :=
    original_regular_point_has_chart_cutoff_inside_native_open S.bundle S.adjoint a Ω1 hΩ1 haW
  let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  obtain ⟨C,hC,hCb⟩ := original_actual_regular_region_L4_by_same_regional_native_H1
    S.bundle S.adjoint S.metricData.metric a S.measure hS.volume bF ASDDomains.coefficientBasis
      S.reference.val.val S.nativeAdjoint degree χ hχ hc hs
  let Vamb : Set (Completion.Ambient disk) := Subtype.val '' V
  have hVamb : IsOpen Vamb :=
    S.completion.complementOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hpre : {q : ASDGeometry.Complement S.completion | q.val ∈ Vamb} = V := by
    ext q
    constructor
    · rintro ⟨y,hy,hyq⟩
      exact (Subtype.ext hyq : y=q) ▸ hy
    · intro hq
      exact ⟨q,hq,rfl⟩
  refine ⟨Vamb,C,hVamb,⟨a,ha,rfl⟩,?_,hC,?_⟩
  · rintro y ⟨q,hq,rfl⟩
    exact hVΩ hq
  · intro T hT hNative
    rw [hpre]
    exact hCb V Ω1 hV.measurableSet hΩ1.measurableSet hVsource hplateau hFoot T hT
      (fun j => (hNative j).aestronglyMeasurable)

#print axioms same_original_raw_axis_point_inside_open_has_regional_native_H1_L4_neighborhood
#print axioms same_original_raw_regular_point_inside_open_has_regional_native_H1_L4_neighborhood
run_cmd Lean.logInfo "AGY30:EVERY_ACTUAL_AXIS_AND_REGULAR_POINT_IN_PRESCRIBED_AMBIENT_OPEN_HAS_SMALLER_AMBIENT_OPEN_WITH_UNIFORM_NATIVE_L4_BY_SAME_ZERO_FIRST_NATIVE_L2_ON_PRESCRIBED_REGION_FOR_ALL_NATIVE_SMOOTH_TENSORS_ACTUAL_INPUTS_SUPPLIED_NOT_COMPACT_PLATEAU_FINITE_COVER_OR_GLOBAL_END_SUM_NOT_PASS"
end SameOriginalNativeRegionalH1L4On


section SameOriginalCompactInsideOpenNativeH1L4

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2800000 in
theorem same_original_raw_compact_ambient_inside_open_has_regional_native_H1_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (B W : Set (Completion.Ambient disk)), IsCompact B → IsOpen W → B ⊆ W →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      OriginalNativeRegionalH1L4BoundOn S degree
        {q : ASDGeometry.Complement S.completion | q.val ∈ W}
        {q : ASDGeometry.Complement S.completion | q.val ∈ B} C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree B W hB hW hBW
  classical
  let Ω1 : Set (ASDGeometry.Complement S.completion) := {q | q.val ∈ W}
  have hlocal : ∀ x : B, ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      IsOpen V ∧ x.val ∈ V ∧ V ⊆ W ∧ C ≠ ⊤ ∧
        OriginalNativeRegionalH1L4BoundOn S degree Ω1
          {q : ASDGeometry.Complement S.completion | q.val ∈ V} C := by
    intro x
    by_cases haxis : x.val ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,hs⟩ := haxis
      have hsW : Completion.surfaceMap disk s ∈ W := hs.symm ▸ hBW x.property
      obtain ⟨V,C,hV,hx,hVW,hC,hb⟩ :=
        same_original_raw_axis_point_inside_open_has_regional_native_H1_L4_neighborhood
          S hS q0 degree s W hW hsW
      exact ⟨V,C,hV,hs ▸ hx,hVW,hC,hb⟩
    · let a : ASDGeometry.Complement S.completion := ⟨x.val,haxis⟩
      exact same_original_raw_regular_point_inside_open_has_regional_native_H1_L4_neighborhood
        S hS degree a W hW (hBW x.property)
  choose V C hV hx hVW hC hBound using hlocal
  have hcover : B ⊆ ⋃ x : B, V x := by
    intro x hxB
    exact Set.mem_iUnion.mpr ⟨⟨x,hxB⟩,hx ⟨x,hxB⟩⟩
  obtain ⟨t,ht⟩ := hB.elim_finite_subcover V hV hcover
  let Vn := fun x : B => {q : ASDGeometry.Complement S.completion | q.val ∈ V x}
  let Bn : Set (ASDGeometry.Complement S.completion) := {q | q.val ∈ B}
  have hBn : Bn ⊆ Ω1 := fun q hq => hBW hq
  have hVn (x : B) : Vn x ⊆ Ω1 := fun q hq => hVW x hq
  have hcoverN : Bn ⊆ ⋃ x ∈ t, Vn x := by
    intro q hq
    obtain ⟨x,hxV⟩ := Set.mem_iUnion.mp (ht hq)
    obtain ⟨hxt,hqV⟩ := Set.mem_iUnion.mp hxV
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hxt,hqV⟩⟩
  refine ⟨(∑ x ∈ t, C x^4) ^ (1/4 : ℝ),
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.sum_ne_top.mpr (fun x hx => ENNReal.pow_ne_top (hC x))),?_⟩
  intro T hT hNative
  let μ1 := S.measure.restrict Ω1
  let f := fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (T q)‖
  have hfm : AEStronglyMeasurable f μ1 := by
    have h0 := (hNative (0 : Fin 2)).aestronglyMeasurable
    change AEStronglyMeasurable f μ1 at h0
    exact h0
  let N := ∑ j : Fin 2, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2 μ1
  have hb (x : B) (hx : x ∈ t) : eLpNorm f 4 (μ1.restrict (Vn x)) ≤ C x*N := by
    rw [Measure.restrict_restrict_of_subset (hVn x)]
    exact hBound x T hT hNative
  have hμB : μ1.restrict Bn = S.measure.restrict Bn := Measure.restrict_restrict_of_subset hBn
  change eLpNorm f 4 (S.measure.restrict Bn) ≤ (∑ x ∈ t, C x^4) ^ (1/4 : ℝ)*N
  rw [← hμB]
  exact original_finite_regional_L4_bound_by_same_norm μ1 f hfm t Vn Bn hcoverN C N hb

#print axioms same_original_raw_compact_ambient_inside_open_has_regional_native_H1_L4_bound
run_cmd Lean.logInfo "AGY30:EVERY_ACTUAL_COMPACT_AMBIENT_REGION_IN_PRESCRIBED_AMBIENT_OPEN_INCLUDING_AXIS_HAS_UNIFORM_NATIVE_SCALAR_CFC_L4_BY_SAME_ZERO_FIRST_NATIVE_L2_ON_PRESCRIBED_REGION_FOR_ALL_NATIVE_SMOOTH_TENSORS_ORIGINAL_MEASURE_RESTRICTION_AND_FINITE_FOURTH_MOMENT_COVER_NO_FULL_AXIS_TIME_PULLBACK_ASSUMPTION_NOT_ACTUAL_END_SLAB_OR_GLOBAL_SUM_NOT_PASS"
end SameOriginalCompactInsideOpenNativeH1L4


section SameOriginalFixedEndInnerPlateauH1L4

theorem original_actual_end_inner_plateau_subset_open_fixed_plateau
    {K : Representative} {disk : ImmersedDisk K} (side : Bool) :
    ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (15/8) (17/8) ⊆
      ASDGeometry.openEndMap (d := disk) side ''
        {z : UnitS3 × Completion.PositiveTime | (7/4 : ℝ) < z.2.val ∧ z.2.val < (9/4 : ℝ)} := by
  rintro x ⟨z,hz,rfl⟩
  refine ⟨z,⟨?_,?_⟩,rfl⟩
  · have hlo : (15/8 : ℝ) ≤ z.2.val := hz.1
    linarith
  · have hhi : z.2.val ≤ (17/8 : ℝ) := hz.2
    linarith

theorem original_native_end_open_fixed_plateau_subset_original_closed_plateau
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) (side : Bool) :
    {q : ASDGeometry.Complement G | q.val ∈ ASDGeometry.openEndMap (d := disk) side ''
      {z : UnitS3 × Completion.PositiveTime | (7/4 : ℝ) < z.2.val ∧ z.2.val < (9/4 : ℝ)}} ⊆
        originalNativeEndFixedPlateau G side := by
  rintro q ⟨z,hz,hzq⟩
  exact ⟨z,⟨hz.1.le,hz.2.le⟩,hzq⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_fixed_end_inner_plateau_H1_L4_from_same_native_first_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ) (side : Bool),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      OriginalNativeRegionalH1L4BoundOn S degree
        {q : ASDGeometry.Complement S.completion | q.val ∈ ASDGeometry.openEndMap (d := disk) side ''
          {z : UnitS3 × Completion.PositiveTime | (7/4 : ℝ) < z.2.val ∧ z.2.val < (9/4 : ℝ)}}
        {q : ASDGeometry.Complement S.completion | q.val ∈ ASDGeometry.openEndMap (d := disk) side ''
          originalClosedCylinderSlab (15/8) (17/8)} C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree side
  exact same_original_raw_compact_ambient_inside_open_has_regional_native_H1_L4_bound S hS q0 degree _ _
    (original_actual_ambient_end_closed_slab_isCompact S.completion side (15/8) (17/8) (by norm_num))
      (original_actual_ambient_end_open_slab_isOpen S.completion side (7/4) (9/4))
        (original_actual_end_inner_plateau_subset_open_fixed_plateau side)

#print axioms original_actual_end_inner_plateau_subset_open_fixed_plateau
#print axioms original_native_end_open_fixed_plateau_subset_original_closed_plateau
#print axioms same_original_raw_fixed_end_inner_plateau_H1_L4_from_same_native_first_jets
run_cmd Lean.logInfo "AGY30:SAME_RAW_ACTUAL_FULL_AMBIENT_END_INNER_SLAB_15_OVER8_TO17_OVER8_INCLUDING_AXIS_HAS_UNIFORM_NATIVE_H1_L4_FROM_SAME_FIRST_JETS_ON_OPEN7_OVER4_TO9_OVER4_STRICTLY_INSIDE_PUBLISHED_TIME_PULLBACK_JET_IDENTITY_REGION_ORIGINAL_SLAB_VALUES_UNCHANGED_NOT_TRANSLATED_REGIONAL_MEASURE_OR_GLOBAL_END_SUM_NOT_PASS"
end SameOriginalFixedEndInnerPlateauH1L4


section OriginalNativeTimeOpenRegionalLp

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem original_native_smooth_partial_isometry_open_regional_eLpNorm_comp
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        g.tensor q u v = g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u)
          (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ (Ω : Set (ASDGeometry.Complement G)), IsOpen Ω → Ω ⊆ f.source →
    ∀ {V : Type v} [NormedAddCommGroup V] (F : ASDGeometry.Complement G → V),
      AEStronglyMeasurable F μ → ∀ p : ℝ≥0∞,
      eLpNorm (F ∘ f) p (μ.restrict Ω) = eLpNorm F p (μ.restrict (f '' Ω)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ f hf hmetric Ω hΩ hΩsource V _ F hF p
  let R := f.restrOpen Ω hΩ
  have hRF : (R : ASDGeometry.Complement G → ASDGeometry.Complement G) = f := rfl
  have hsource : R.source = Ω := by
    rw [OpenPartialHomeomorph.restrOpen_source,Set.inter_eq_right.mpr hΩsource]
  have htarget : R.target = f '' Ω := by
    rw [← R.image_source_eq_target,hsource]
    rfl
  have hRs : R.source ⊆ f.source := fun q hq => hΩsource (hsource ▸ hq)
  have hR : ContMDiffOn (𝓡 4) (𝓡 4) ∞ R R.source := hf.mono hRs
  have hmetricR : ∀ q ∈ R.source, ∀ u v : TangentSpace (𝓡 4) q,
      g.tensor q u v = g.tensor (R q) (mfderiv (𝓡 4) (𝓡 4) R q u)
        (mfderiv (𝓡 4) (𝓡 4) R q v) := fun q hq u v => hmetric q (hRs hq) u v
  have hmap := original_native_smooth_partial_isometry_preserves_original_metric_volume G g μ hμ R hR hmetricR
  rw [hRF,hsource,htarget] at hmap
  have hfAE : AEMeasurable f (μ.restrict Ω) :=
    (f.continuousOn.mono hΩsource).aemeasurable hΩ.measurableSet
  have hFmap : AEStronglyMeasurable F (Measure.map f (μ.restrict Ω)) := by
    rw [hmap]
    exact hF.restrict
  have hnorm := eLpNorm_map_measure (p := p) hFmap hfAE
  rw [hmap] at hnorm
  exact hnorm.symm

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 1900000 in
theorem same_original_raw_time_isometry_supplies_exact_open_regional_scalar_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ (Ω : Set (ASDGeometry.Complement S.completion)), IsOpen Ω → Ω ⊆ f.source →
    ∀ {V : Type v} [NormedAddCommGroup V]
      (F : ASDGeometry.Complement S.completion → V), MemLp F 2 S.measure →
    ∀ (r0 : ASDGeometry.Complement S.completion → ℝ),
      (∀ q ∈ Ω, r0 q = ‖F (f q)‖) →
      MemLp r0 2 (S.measure.restrict Ω) ∧
        eLpNorm r0 2 (S.measure.restrict Ω) = eLpNorm F 2 (S.measure.restrict (f '' Ω)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro f hf hmetric Ω hΩ hΩsource V _ F hF r0 hread
  have heq : r0 =ᵐ[S.measure.restrict Ω] (fun q => ‖F (f q)‖) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with q hq
    exact hread q hq
  have hnorm := original_native_smooth_partial_isometry_open_regional_eLpNorm_comp S.completion
    S.metricData.metric S.measure hS.volume f hf hmetric Ω hΩ hΩsource (fun q => ‖F q‖)
      hF.aestronglyMeasurable.norm 2
  have hb : eLpNorm r0 2 (S.measure.restrict Ω) = eLpNorm F 2 (S.measure.restrict (f '' Ω)) := by
    calc
      _ = eLpNorm (fun q => ‖F (f q)‖) 2 (S.measure.restrict Ω) := eLpNorm_congr_ae heq
      _ = eLpNorm (fun q => ‖F q‖) 2 (S.measure.restrict (f '' Ω)) := hnorm
      _ = _ := eLpNorm_norm _ hF.aestronglyMeasurable.restrict
  refine ⟨?_,hb⟩
  rw [memLp_iff,hb]
  exact (eLpNorm_mono_measure F Measure.restrict_le_self).trans_lt hF.eLpNorm_lt_top

#print axioms original_native_smooth_partial_isometry_open_regional_eLpNorm_comp
#print axioms same_original_raw_time_isometry_supplies_exact_open_regional_scalar_L2
run_cmd Lean.logInfo "AGY30:ACTUAL_SMOOTH_PARTIAL_TIME_ISOMETRY_PRESERVES_EXACT_ORIGINAL_REGIONAL_LP_ON_EVERY_OPEN_SUBREGION_AND_ORIGINAL_IMAGE_NOT_ONLY_GLOBAL_BOUND_SAME_SOURCE_MEMLP_SUPPLIES_SCALAR_NORM_AES_AND_EXACT_REGIONAL_L2_NOT_YET_END_TRANSLATED_SLAB_VALUES_OR_BOUNDED_OVERLAP_SUM_NOT_PASS"
end OriginalNativeTimeOpenRegionalLp


section OriginalNativeEndOpenSlabH1L4

def originalNativeEndOpenSlab
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a b : ℝ) : Set (ASDGeometry.Complement G) :=
  {q | q.val ∈ ASDGeometry.openEndMap (d := disk) side ''
    {z : UnitS3 × Completion.PositiveTime | a < z.2.val ∧ z.2.val < b}}

theorem original_native_end_open_slab_full_value
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a b : ℝ) :
    originalNativeEndOpenSlab G side a b =
      {q : ASDGeometry.Complement G | q.val ∈ ASDGeometry.openEndMap (d := disk) side ''
        {z : UnitS3 × Completion.PositiveTime | a < z.2.val ∧ z.2.val < b}} := rfl

theorem original_native_end_open_slab_isOpen
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a b : ℝ) : IsOpen (originalNativeEndOpenSlab G side a b) :=
  (original_actual_ambient_end_open_slab_isOpen G side a b).preimage continuous_subtype_val

theorem original_native_end_open_slab_subset_original_end
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (region : Set (ASDGeometry.Complement G))
    (hread : ∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q)
    (a b : ℝ) (ha : 1 ≤ a) : originalNativeEndOpenSlab G side a b ⊆ region := by
  rintro q ⟨z,hz,hzq⟩
  have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hzq]
    exact q.property
  exact (hread q).mpr ⟨z,hOff,lt_of_le_of_lt ha hz.1,Subtype.ext hzq⟩

theorem original_native_end_open_slab_subset_closed_slab
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a b : ℝ) : originalNativeEndOpenSlab G side a b ⊆
      {q : ASDGeometry.Complement G | q.val ∈ ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab a b} := by
  rintro q ⟨z,hz,hzq⟩
  exact ⟨z,⟨hz.1.le,hz.2.le⟩,hzq⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
theorem same_original_raw_fixed_end_open_inner_H1_L4_from_same_native_first_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ) (side : Bool),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      OriginalNativeRegionalH1L4BoundOn S degree
        (originalNativeEndOpenSlab S.completion side (7/4) (9/4))
        (originalNativeEndOpenSlab S.completion side (15/8) (17/8)) C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree side
  obtain ⟨C,hC,hCb⟩ := same_original_raw_fixed_end_inner_plateau_H1_L4_from_same_native_first_jets S hS q0 degree side
  refine ⟨C,hC,?_⟩
  intro T hT hNative
  apply (eLpNorm_mono_measure _ (Measure.restrict_mono_set S.measure
    (original_native_end_open_slab_subset_closed_slab S.completion side (15/8) (17/8)))).trans
  exact hCb T hT hNative

#print axioms original_native_end_open_slab_full_value
#print axioms original_native_end_open_slab_isOpen
#print axioms original_native_end_open_slab_subset_original_end
#print axioms same_original_raw_fixed_end_open_inner_H1_L4_from_same_native_first_jets
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_OPEN_END_SLAB_LITERAL_VALUES_OPENNESS_AND_ORIGINAL_END_MEMBERSHIP_AND_FIXED_INNER_OPEN_H1_L4_FROM_SAME_OUTER_OPEN_FIRST_JETS_SUPPLIED_FOR_EXACT_PARTIAL_TIME_MEASURE_TRANSPORT_NOT_TRANSLATED_CORE_ESTIMATE_OR_BOUNDED_OVERLAP_SUM_NOT_PASS"
end OriginalNativeEndOpenSlabH1L4


section SameOriginalActualTranslatedCoreRegionalH1L4

theorem original_native_end_open_slab_mono
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a b a' b' : ℝ) (ha : a' ≤ a) (hb : b ≤ b') :
    originalNativeEndOpenSlab G side a b ⊆ originalNativeEndOpenSlab G side a' b' := by
  rintro q ⟨z,hz,hzq⟩
  exact ⟨z,⟨lt_of_le_of_lt ha hz.1,lt_of_lt_of_le hz.2 hb⟩,hzq⟩

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_actual_time_translated_core_regional_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk)),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : ℝ) (ha : 0 ≤ a),
    ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion),
      f.source = region ∧ ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) ∧
      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz a ha)) ∧
      ∀ (k : ℕ), 1 ≤ k →
      ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k,
        eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (c.val.val q)‖) 4
              (S.measure.restrict (f '' originalNativeEndOpenSlab S.completion side (15/8) (17/8))) ≤ C*∑ j : Fin 2,
          eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
              ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
                S.metricData.metric S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j.val q)‖) 2
                  (S.measure.restrict (f '' originalNativeEndOpenSlab S.completion side (7/4) (9/4))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree side region hregion hread p0 hp0
  obtain ⟨C,hC,hCb⟩ := same_original_raw_fixed_end_open_inner_H1_L4_from_same_native_first_jets S hS q0 degree side
  refine ⟨C,hC,?_⟩
  intro a ha
  obtain ⟨f,hsource,hmap,hf,hfi,hmetric,hforward,hpull⟩ :=
    same_original_raw_fixed_plateau_time_pullback_supplies_all_native_jet_norms S hS side region hregion hread p0 hp0 a ha
  refine ⟨f,hsource,hf,hmetric,hforward,?_⟩
  intro k hk c
  let T1 := c.val.val
  have hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1 := c.val.property.1
  obtain ⟨T0,hT0,hJets⟩ := hpull degree T1 hT1
  let Ω0 := originalNativeEndOpenSlab S.completion side (15/8) (17/8)
  let Ω1 := originalNativeEndOpenSlab S.completion side (7/4) (9/4)
  have hΩ0 : IsOpen Ω0 := original_native_end_open_slab_isOpen S.completion side (15/8) (17/8)
  have hΩ1 : IsOpen Ω1 := original_native_end_open_slab_isOpen S.completion side (7/4) (9/4)
  have h01 : Ω0 ⊆ Ω1 := original_native_end_open_slab_mono S.completion side _ _ _ _ (by norm_num) (by norm_num)
  have h1source : Ω1 ⊆ f.source := by
    rw [hsource]
    exact original_native_end_open_slab_subset_original_end S.completion side region hread (7/4) (9/4) (by norm_num)
  have h0source : Ω0 ⊆ f.source := h01.trans h1source
  have h1plateau : Ω1 ⊆ originalNativeEndFixedPlateau S.completion side :=
    original_native_end_open_fixed_plateau_subset_original_closed_plateau S.completion side
  let R1 := fun (j : Fin 2) q => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T1 hT1 j.val q)
  let R0 := fun (j : Fin 2) q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T0 hT0 j.val q)‖
  have hMem (j : Fin 2) : MemLp (R1 j) 2 S.measure := by
    let j' : Fin (k+1) := ⟨j.val,Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.isLt) hk)⟩
    exact (original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint degree k c j').trans_lt ENNReal.ofReal_lt_top
  have hTransport (j : Fin 2) : MemLp (R0 j) 2 (S.measure.restrict Ω1) ∧
      eLpNorm (R0 j) 2 (S.measure.restrict Ω1) = eLpNorm (R1 j) 2 (S.measure.restrict (f '' Ω1)) :=
    same_original_raw_time_isometry_supplies_exact_open_regional_scalar_L2 S hS f hf hmetric Ω1 hΩ1 h1source
      (R1 j) (hMem j) (R0 j) (fun q hq => hJets q (h1plateau hq) j.val)
  have hLocal := hCb T0 hT0 (fun j => (hTransport j).1)
  have hScalar : AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (c.val.val q)‖) S.measure := by
    have h0 := (hMem (0 : Fin 2)).aestronglyMeasurable.norm
    change AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (c.val.val q)‖) S.measure at h0
    exact h0
  let P1 := fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)‖
  let P0 := fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T0 q)‖
  have hValue : P0 =ᵐ[S.measure.restrict Ω0] P1 ∘ f := by
    filter_upwards [ae_restrict_mem hΩ0.measurableSet] with q hq
    have hv := hJets q (h1plateau (h01 hq)) 0
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hv
    change P0 q = P1 (f q) at hv
    exact hv
  have hnorm := original_native_smooth_partial_isometry_open_regional_eLpNorm_comp S.completion
    S.metricData.metric S.measure hS.volume f hf hmetric Ω0 hΩ0 h0source P1 hScalar 4
  have hLHS : eLpNorm P1 4 (S.measure.restrict (f '' Ω0)) = eLpNorm P0 4 (S.measure.restrict Ω0) :=
    hnorm.symm.trans (eLpNorm_congr_ae hValue).symm
  have hRHS : (∑ j : Fin 2, eLpNorm (R0 j) 2 (S.measure.restrict Ω1)) =
      ∑ j : Fin 2, eLpNorm (fun q => ‖R1 j q‖) 2 (S.measure.restrict (f '' Ω1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hTransport j).2.trans (eLpNorm_norm _ (hMem j).aestronglyMeasurable.restrict).symm
  change eLpNorm P0 4 (S.measure.restrict Ω0) ≤ C*∑ j : Fin 2, eLpNorm (R0 j) 2 (S.measure.restrict Ω1) at hLocal
  rw [hRHS] at hLocal
  calc
    _ = eLpNorm P0 4 (S.measure.restrict Ω0) := hLHS
    _ ≤ _ := hLocal

#print axioms same_original_raw_actual_time_translated_core_regional_H1_L4
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_HAS_ONE_CONSTANT_BEFORE_ALL_NONNEGATIVE_TIME_SHIFTS_ORDERS_K_AT_LEAST_ONE_AND_ORIGINAL_CORES_FOR_ACTUAL_INNER_IMAGE_L4_BY_SAME_FIRST_JETS_OUTER_IMAGE_L2_ACTUAL_PARTIAL_TIME_ISOMETRY_T0_AND_ALL_REGIONAL_AES_L2_VALUES_SUPPLIED_NO_FULL_AXIS_SMOOTH_PULLBACK_ASSUMPTION_NOT_TRANSLATED_SLAB_IDENTIFICATION_OR_GLOBAL_BOUNDED_OVERLAP_SUM_NOT_PASS"
end SameOriginalActualTranslatedCoreRegionalH1L4


section OriginalActualTimeImageOfNativeOpenSlab

set_option maxHeartbeats 1800000 in
theorem original_actual_time_map_image_of_native_open_slab
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a : ℝ) (ha : 0 ≤ a)
    (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
    (hforward : ∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      f (ASDGeometry.endPoint G side z hz) =
        ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G side z hz a ha))
    (l r : ℝ) (hl : 1 ≤ l) :
    f '' originalNativeEndOpenSlab G side l r = originalNativeEndOpenSlab G side (l+a) (r+a) := by
  ext q
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hzy⟩ := hy
    have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hzy]
      exact y.property
    have hpoint : ASDGeometry.endPoint G side z hOff = y := Subtype.ext hzy
    have hval : f y = ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
        (original_actual_end_time_shift_preserves_complement G side z hOff a ha) := by
      rw [← hpoint]
      exact hforward z (lt_of_le_of_lt hl hz.1) hOff
    refine ⟨originalCylinderTimeShift a ha z,⟨?_,?_⟩,?_⟩
    · change l+a < z.2.val+a
      linarith [hz.1]
    · change z.2.val+a < r+a
      linarith [hz.2]
    · exact (congrArg Subtype.val hval).symm
  · rintro ⟨w,hw,hwq⟩
    have ht : 1 < w.2.val-a := by linarith [hw.1]
    let t : Completion.PositiveTime := ⟨w.2.val-a,lt_trans (by norm_num : (0 : ℝ)<1) ht⟩
    let z : UnitS3 × Completion.PositiveTime := (w.1,t)
    have hwOff : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hwq]
      exact q.property
    have hzOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) :=
      original_actual_end_retime_preserves_complement G side w hwOff t
    let y := ASDGeometry.endPoint G side z hzOff
    have hy : y ∈ originalNativeEndOpenSlab G side l r := by
      refine ⟨z,⟨?_,?_⟩,rfl⟩
      · change l < w.2.val-a
        linarith [hw.1]
      · change w.2.val-a < r
        linarith [hw.2]
    have hshift : originalCylinderTimeShift a ha z = w := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (w.2.val-a)+a = w.2.val
        ring
    refine ⟨y,hy,?_⟩
    apply Subtype.ext
    calc
      (f y).val = ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha z) :=
        congrArg Subtype.val (hforward z ht hzOff)
      _ = ASDGeometry.openEndMap (d := disk) side w := congrArg (ASDGeometry.openEndMap (d := disk) side) hshift
      _ = q.val := hwq

#print axioms original_actual_time_map_image_of_native_open_slab
end OriginalActualTimeImageOfNativeOpenSlab

section SameOriginalActualTranslatedSlabCoreH1L4

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_actual_translated_open_slab_core_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk)),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : ℝ), 0 ≤ a → ∀ (k : ℕ), 1 ≤ k →
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
      eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (c.val.val q)‖) 4
            (S.measure.restrict (originalNativeEndOpenSlab S.completion side ((15/8)+a) ((17/8)+a))) ≤ C*∑ j : Fin 2,
        eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
              S.metricData.metric S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j.val q)‖) 2
                (S.measure.restrict (originalNativeEndOpenSlab S.completion side ((7/4)+a) ((9/4)+a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree side region hregion hread p0 hp0
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_time_translated_core_regional_H1_L4
    S hS q0 degree side region hregion hread p0 hp0
  refine ⟨C,hC,?_⟩
  intro a ha k hk c
  obtain ⟨f,hsource,hf,hmetric,hforward,hBound⟩ := hCb a ha
  have h0 := original_actual_time_map_image_of_native_open_slab S.completion side a ha f hforward
    (15/8) (17/8) (by norm_num)
  have h1 := original_actual_time_map_image_of_native_open_slab S.completion side a ha f hforward
    (7/4) (9/4) (by norm_num)
  have hb := hBound k hk c
  rw [h0,h1] at hb
  exact hb

#print axioms same_original_raw_actual_translated_open_slab_core_H1_L4
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_TIME_MAP_INNER_OUTER_IMAGES_ARE_LITERAL_TRANSLATED_NATIVE_OPEN_SLABS_AND_ONE_CONSTANT_CONTROLS_ALL_TRANSLATIONS_K_AT_LEAST_ONE_SAME_ORIGINAL_CORES_FROM_SAME_TRANSLATED_FIRST_JET_L2_NO_CHANGED_REFERENCE_MEASURE_OR_FULL_AXIS_PULLBACK_REGULARITY_NOT_BOUNDED_OVERLAP_GLOBAL_SUM_NOT_PASS"
end SameOriginalActualTranslatedSlabCoreH1L4

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
