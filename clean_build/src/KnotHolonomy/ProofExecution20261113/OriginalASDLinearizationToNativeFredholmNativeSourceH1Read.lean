import KnotHolonomy.FullContracts20261013.ASDSetup

import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization

import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Topology.Constructions

import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets

import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport

noncomputable section

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 4500000

set_option debug.skipKernelTC false



namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm



universe u v



/-!

Actual constructions for corrected contract r2. The previous contract's

obstruction candidates remain preserved in temp/LAST_LOCAL_CANDIDATE.lean.

The required public ASD theorem is still under construction.

-/









section ActualGivenSourceCoverRead

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)

def actualOriginalSourceSobolevEquiv : SX ≃ᵢ
    ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k where
  toFun x := ⟨x.val,by
    change x.val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k
    rw [← hSX]
    exact x.property⟩
  invFun x := ⟨x.val,by
    change x.val ∈ (SX : Set (ASDLinearization.SourceSpace S.measure k))
    rw [hSX]
    exact x.property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  isometry_toFun := Isometry.of_dist_eq (fun _ _ => rfl)

theorem actual_original_source_sobolev_equiv_value (x : SX) :
    (actualOriginalSourceSobolevEquiv S k SX hSX x).val = x.val := rfl

theorem actual_original_source_sobolev_equiv_core
    (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k) :
    actualOriginalSourceSobolevEquiv S k SX hSX (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
      ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b := by
  apply Subtype.ext
  rfl

variable (hGeom : S.GeometryConditions)
variable (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)

local notation "SourceCoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

def actualOriginalSourceSelectedCoverRead : X → SourceCoverLp :=
  fun x => actualOriginalSobolevSelectedCoverLp S hGeom s hP L hL hLU 1 k
    (actualOriginalSourceSobolevEquiv S k SX hSX (IX x))

theorem actual_original_source_selected_cover_read_lipschitz :
    ∃ C : NNReal, LipschitzWith C
      (actualOriginalSourceSelectedCoverRead S k SX hSX hGeom s hP L hL hLU X IX) := by
  obtain ⟨C,hC⟩ := actual_original_sobolev_selected_cover_Lp_lipschitz S hGeom s hP L hL hLU 1 k
  refine ⟨C * ‖IX.toContinuousLinearMap‖₊,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 := hC.dist_le_mul
    (actualOriginalSourceSobolevEquiv S k SX hSX (IX x))
    (actualOriginalSourceSobolevEquiv S k SX hSX (IX y))
  rw [(actualOriginalSourceSobolevEquiv S k SX hSX).dist_eq] at h1
  have h2 : dist (IX x) (IX y) ≤ ‖IX.toContinuousLinearMap‖ * dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact IX.toContinuousLinearMap.le_opNorm (x-y)
  change dist (actualOriginalSobolevSelectedCoverLp S hGeom s hP L hL hLU 1 k
      (actualOriginalSourceSobolevEquiv S k SX hSX (IX x)))
    (actualOriginalSobolevSelectedCoverLp S hGeom s hP L hL hLU 1 k
      (actualOriginalSourceSobolevEquiv S k SX hSX (IX y))) ≤ _
  calc
    _ ≤ (C : ℝ) * dist (IX x) (IX y) := h1
    _ ≤ (C : ℝ) * (‖IX.toContinuousLinearMap‖ * dist x y) :=
      mul_le_mul_of_nonneg_left h2 C.coe_nonneg
    _ = _ := by simp only [NNReal.coe_mul,coe_nnnorm,mul_assoc]

theorem actual_original_source_selected_cover_read_core_value
    (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k)
    (x : X)
    (hx : (IX x : ASDLinearization.SourceSpace S.measure k) =
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b) :
    actualOriginalSourceSelectedCoverRead S k SX hSX hGeom s hP L hL hLU X IX x =
      actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU 1 k b := by
  have h : actualOriginalSourceSobolevEquiv S k SX hSX (IX x) =
      ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b := by
    apply Subtype.ext
    exact hx
  unfold actualOriginalSourceSelectedCoverRead
  rw [h]
  exact actual_original_sobolev_selected_cover_Lp_ofCore S hGeom s hP L hL hLU 1 k b

run_cmd recordBoundary "ACTUAL_GIVEN_SOURCE_SX_IX_SELECTED_COVER_READ_AND_ORIGINAL_CORE_VALUE_END"
#print axioms actualOriginalSourceSobolevEquiv
#print axioms actual_original_source_sobolev_equiv_value
#print axioms actual_original_source_sobolev_equiv_core
#print axioms actualOriginalSourceSelectedCoverRead
#print axioms actual_original_source_selected_cover_read_lipschitz
#print axioms actual_original_source_selected_cover_read_core_value

end ActualGivenSourceCoverRead


section ActualOriginalCoreChartFiniteLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

def actualOriginalCoreChartSmoothTensor
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    originalChartSmoothTensors S.bundle (S.atlas.charts s) p := ⟨a.val.val,a.property s⟩

theorem actual_original_core_chart_smooth_tensor_value
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    (actualOriginalCoreChartSmoothTensor S s p k a).val = a.val.val := rfl

theorem actual_original_chart_cover_read_finite_linear_combination
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p : ℕ)
    {I : Type v} [Fintype I] (c : I → ℝ)
    (a : I → originalChartSmoothTensors S.bundle (S.atlas.charts s) p)
    (z : ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    originalFullCoverTensorRead S.bundle (S.atlas.charts s) p (∑ i, c i • a i) z =
      ∑ i, c i • originalFullCoverTensorRead S.bundle (S.atlas.charts s) p (a i) z := by
  classical
  rw [map_sum]
  simp only [map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply]

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_CHART_VALUE_AND_FINITE_LINEAR_SELECTED_READ_END"
#print axioms actualOriginalCoreChartSmoothTensor
#print axioms actual_original_core_chart_smooth_tensor_value
#print axioms actual_original_chart_cover_read_finite_linear_combination
run_cmd do
  let env ← Lean.getEnv
  for name in [`LinearMap.extendOfNorm, `Finsupp.linearCombination] do
    Lean.logInfo m!"AGY31_DENSE_LINEAR_API {name}: {env.contains name}"

end ActualOriginalCoreChartFiniteLinear


section ActualOriginalZeroJetZero

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_zero_jet_of_zero
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (0 : ASDAdjoint.CovariantTensor S.bundle p) 0 =
      (fun _ => 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  funext q
  rw [actual_original_native_zero_jet_readout]
  exact map_zero _

theorem actual_original_native_zero_jet_cover_read_of_zero
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p : ℕ) :
    actualOriginalNativeWeightedJetCoverRead S s p 0 (0 : ASDAdjoint.CovariantTensor S.bundle p) =
      (fun _ => 0) := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  funext z
  unfold actualOriginalNativeWeightedJetCoverRead
  split
  · exact congrFun (actual_original_native_zero_jet_of_zero S p) _
  · rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_ZERO_JET_AND_FULL_COVER_READ_OF_ZERO_END"
#print axioms actual_original_native_zero_jet_of_zero
#print axioms actual_original_native_zero_jet_cover_read_of_zero

end ActualOriginalZeroJetZero


section ActualOriginalChartTensorCoverL2Norm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_chart_tensor_selected_cover_L2_norm_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
      (_hM0 : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0) 2 S.measure),
      eLpNorm (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) 2 (muc.restrict L) ≤
        ENNReal.ofReal (B^p) * eLpNorm
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) T 0) 2 S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  obtain ⟨B,_C,hB,_hC,hbound⟩ := actual_raw_original_tensor_lift_two_sided_compact_bound S hGeom s L hL
  refine ⟨B,hB,?_⟩
  intro p T hT hM0
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
  let C := (S.atlas.charts s).chart
  let e := actualNativeNormalCoordinates S.completion C hP
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT
  let readT := actualOriginalNativeWeightedJetCoverRead S s p 0 T
  let oldT := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) T 0
  have hAE : AEStronglyMeasurable theta (muc.restrict L) :=
    ((original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T hT).continuousOn.mono
      hLU).aestronglyMeasurable hL.isClosed.measurableSet
  have haxis : ∀ᵐ z ∂muc, ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using
      (withDensity_absolutelyContinuous (volume : Measure (Model 4))
        (fun z => ENNReal.ofReal (rho z))) actual_normal_coordinate_axis_volume_zero
  have hpoint : ∀ᵐ z ∂muc.restrict L, ‖theta z‖ ≤ B^p * ‖readT z‖ := by
    filter_upwards [ae_restrict_of_ae haxis,ae_restrict_mem hL.isClosed.measurableSet] with z hz hzL
    have hzV : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu C := by
      rw [actual_off_axis_source_eq]
      exact ⟨hLU hzL,hz⟩
    dsimp only [readT]
    rw [actual_original_native_weighted_jet_cover_read_at S s p 0 T ⟨z,hzV⟩,
      actual_original_native_zero_jet_readout S p T]
    exact (hbound p T hT ASDDomains.coefficientDimension ASDDomains.coefficientBasis ⟨z,hzV⟩ hzL).1
  have hNorm : eLpNorm theta 2 (muc.restrict L) ≤
      ENNReal.ofReal (B^p) * eLpNorm readT 2 (muc.restrict L) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hAE hpoint 2
  have h0AE : AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (0 : ASDAdjoint.CovariantTensor S.bundle p) 0)
      (S.measure.restrict e.source) := by
    rw [actual_original_native_zero_jet_of_zero S p]
    exact aestronglyMeasurable_const
  have heq : eLpNorm readT 2 muc = eLpNorm oldT 2 (S.measure.restrict e.source) := by
    have hh := actual_original_native_jet_full_cover_eLpNorm_eq_physical_chart S hGeom hP s p 0 T 0
      hM0.aestronglyMeasurable.restrict h0AE
    simpa only [actual_original_native_zero_jet_cover_read_of_zero,
      actual_original_native_zero_jet_of_zero,sub_zero] using hh
  calc
    eLpNorm theta 2 (muc.restrict L) ≤ ENNReal.ofReal (B^p) * eLpNorm readT 2 (muc.restrict L) := hNorm
    _ ≤ ENNReal.ofReal (B^p) * eLpNorm readT 2 muc :=
      mul_le_mul le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le zero_le
    _ = ENNReal.ofReal (B^p) * eLpNorm oldT 2 (S.measure.restrict e.source) := by rw [heq]
    _ ≤ ENNReal.ofReal (B^p) * eLpNorm oldT 2 S.measure :=
      mul_le_mul le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le zero_le

run_cmd recordBoundary "ACTUAL_ORIGINAL_CHART_TENSOR_COVER_L2_NORM_FROM_SAME_OLD_ZERO_JET_END"
#print axioms actual_original_chart_tensor_selected_cover_L2_norm_bound

end ActualOriginalChartTensorCoverL2Norm


section ActualOriginalCoreCoefficientMaps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

def actualOriginalCoreCoefficientJetMap :
    (OriginalCore →₀ ℝ) →ₗ[ℝ] ASDDomains.JetSpace S.measure p k :=
  Finsupp.linearCombination ℝ (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k)

def actualOriginalCoreCoefficientChartTensor :
    (OriginalCore →₀ ℝ) →ₗ[ℝ] originalChartSmoothTensors S.bundle (S.atlas.charts s) p :=
  Finsupp.linearCombination ℝ (actualOriginalCoreChartSmoothTensor S s p k)

theorem actual_original_core_coefficient_jet_single (a : OriginalCore) :
    actualOriginalCoreCoefficientJetMap S p k (Finsupp.single a 1) =
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k a := by
  classical
  simp only [actualOriginalCoreCoefficientJetMap,Finsupp.linearCombination_single,one_smul]

theorem actual_original_core_coefficient_chart_single (a : OriginalCore) :
    actualOriginalCoreCoefficientChartTensor S s p k (Finsupp.single a 1) =
      actualOriginalCoreChartSmoothTensor S s p k a := by
  classical
  simp only [actualOriginalCoreCoefficientChartTensor,Finsupp.linearCombination_single,one_smul]

variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)

local notation "CoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

def actualOriginalCoreCoefficientCoverLp : (OriginalCore →₀ ℝ) →ₗ[ℝ] CoverLp :=
  Finsupp.linearCombination ℝ (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k)

theorem actual_original_core_coefficient_cover_single (a : OriginalCore) :
    actualOriginalCoreCoefficientCoverLp S s p k hGeom hP L hL hLU (Finsupp.single a 1) =
      actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k a := by
  classical
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  simp only [actualOriginalCoreCoefficientCoverLp,Finsupp.linearCombination_single,one_smul]

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_FINITE_COEFFICIENT_JET_CHART_AND_COVER_LINEAR_MAPS_END"
#print axioms actualOriginalCoreCoefficientJetMap
#print axioms actualOriginalCoreCoefficientChartTensor
#print axioms actual_original_core_coefficient_jet_single
#print axioms actual_original_core_coefficient_chart_single
#print axioms actualOriginalCoreCoefficientCoverLp
#print axioms actual_original_core_coefficient_cover_single

end ActualOriginalCoreCoefficientMaps


section ActualOriginalCoreCoefficientValues

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

theorem actual_original_core_coefficient_chart_selected_lift
    (c : OriginalCore →₀ ℝ) :
    Set.EqOn
      (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
        (actualOriginalCoreCoefficientChartTensor S s p k c).val
        (actualOriginalCoreCoefficientChartTensor S s p k c).property)
      (Finsupp.linearCombination ℝ
        (fun a : OriginalCore => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
          a.val.val (a.property s)) c)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  classical
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  have h : originalFullCoverTensorRead S.bundle (S.atlas.charts s) p
      (actualOriginalCoreCoefficientChartTensor S s p k c) =
      Finsupp.linearCombination ℝ
        (fun a : OriginalCore => originalFullCoverTensorRead S.bundle (S.atlas.charts s) p
          (actualOriginalCoreChartSmoothTensor S s p k a)) c := by
    simp only [actualOriginalCoreCoefficientChartTensor,Finsupp.linearCombination_apply,Finsupp.sum,
      map_sum,map_smul]
  intro z hz
  have he := congrArg (fun f : C(ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
      ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) => f ⟨z,hz⟩) h
  have hpoint (a : OriginalCore) :
      originalFullCoverTensorRead S.bundle (S.atlas.charts s) p
        (actualOriginalCoreChartSmoothTensor S s p k a) ⟨z,hz⟩ =
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) z := rfl
  change originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
      (actualOriginalCoreCoefficientChartTensor S s p k c).val
      (actualOriginalCoreCoefficientChartTensor S s p k c).property z =
    (Finsupp.linearCombination ℝ
      (fun a : OriginalCore => originalFullCoverTensorRead S.bundle (S.atlas.charts s) p
        (actualOriginalCoreChartSmoothTensor S s p k a)) c) ⟨z,hz⟩ at he
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,hpoint,Finset.sum_apply,Pi.smul_apply] using he

theorem actual_original_core_coefficient_chart_zero_jet
    (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1)
      (actualOriginalCoreCoefficientChartTensor S s p k c).val 0 =
      Finsupp.linearCombination ℝ (fun a : OriginalCore =>
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0) c := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  funext q
  simp only [actual_original_native_zero_jet_readout S p,actualOriginalCoreCoefficientChartTensor,
    Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul,
    actualOriginalCoreChartSmoothTensor,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]

variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)

local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

theorem actual_original_core_coefficient_cover_Lp_ae_sum
    (c : OriginalCore →₀ ℝ) :
    (fun z => actualOriginalCoreCoefficientCoverLp S s p k hGeom hP L hL hLU c z) =ᵐ[CoverMeasure]
      Finsupp.linearCombination ℝ
        (fun a : OriginalCore => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
          a.val.val (a.property s)) c := by
  classical
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  have h := Lp.coeFn_linearCombination c
    (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k)
  apply h.trans
  exact eventuallyEq_sum fun a _ =>
    (actual_original_core_selected_cover_Lp_value S hGeom s hP L hL hLU p k a).const_smul (c a)

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_COEFFICIENT_CHART_ZERO_JET_AND_COVER_AE_VALUES_END"
#print axioms actual_original_core_coefficient_chart_selected_lift
#print axioms actual_original_core_coefficient_chart_zero_jet
#print axioms actual_original_core_coefficient_cover_Lp_ae_sum

end ActualOriginalCoreCoefficientValues


section ActualOriginalCoefficientNativeZeroControl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)
local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

theorem actual_original_core_coefficient_chart_zero_jet_memLp (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1)
      (actualOriginalCoreCoefficientChartTensor S s p k c).val 0) 2 S.measure := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  rw [actual_original_core_coefficient_chart_zero_jet S s p k c]
  have hh := memLp_finsetSum c.support
    (fun a _ => (a.val.property.2 (0 : Fin (k+1))).const_smul (c a))
  simp only [Fin.val_zero, Pi.smul_apply] at hh
  have hs : (Finsupp.linearCombination ℝ (fun a : OriginalCore =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0) c) =
      (fun q => ∑ a ∈ c.support, c a •
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 q) := by
    funext q
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rw [hs]
  exact hh

theorem actual_original_core_coefficient_jet_zero_ae (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (fun q => (actualOriginalCoreCoefficientJetMap S p k c) (0 : Fin (k+1)) q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1)
        (actualOriginalCoreCoefficientChartTensor S s p k c).val 0 := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let P := PiLp.projₗ (𝕜 := ℝ) 2
    (fun j : Fin (k+1) => Lp
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure)
    (0 : Fin (k+1))
  have h : P (actualOriginalCoreCoefficientJetMap S p k c) =
      Finsupp.linearCombination ℝ (fun a : OriginalCore => P
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a)) c := by
    simp only [actualOriginalCoreCoefficientJetMap,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  have hp : (actualOriginalCoreCoefficientJetMap S p k c) (0 : Fin (k+1)) =
      Finsupp.linearCombination ℝ (fun a : OriginalCore =>
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a) (0 : Fin (k+1))) c := by
    simpa only [P,PiLp.projₗ_apply] using h
  rw [hp,actual_original_core_coefficient_chart_zero_jet S s p k c]
  apply (Lp.coeFn_linearCombination c (fun a : OriginalCore =>
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k a) (0 : Fin (k+1)))).trans
  exact eventuallyEq_sum fun a _ =>
    (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp.const_smul (c a)

theorem actual_original_core_coefficient_chart_zero_jet_norm_le (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1)
      (actualOriginalCoreCoefficientChartTensor S s p k c).val 0) 2 S.measure).toReal ≤
      ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have hv := actual_original_core_coefficient_jet_zero_ae S s p k c
  have hn : ‖(actualOriginalCoreCoefficientJetMap S p k c) (0 : Fin (k+1))‖ =
      (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1)
        (actualOriginalCoreCoefficientChartTensor S s p k c).val 0) 2 S.measure).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hv]
  rw [← hn]
  exact PiLp.norm_apply_le (actualOriginalCoreCoefficientJetMap S p k c) (0 : Fin (k+1))

run_cmd recordBoundary "ACTUAL_ORIGINAL_COEFFICIENT_NATIVE_ZERO_JET_L2_AND_FULL_JET_NORM_CONTROL_END"
#print axioms actual_original_core_coefficient_chart_zero_jet_memLp
#print axioms actual_original_core_coefficient_jet_zero_ae
#print axioms actual_original_core_coefficient_chart_zero_jet_norm_le

end ActualOriginalCoefficientNativeZeroControl


section ActualOriginalCoefficientCoverNorm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_core_coefficient_cover_norm_le
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p k : ℕ)
      (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k →₀ ℝ),
      ‖actualOriginalCoreCoefficientCoverLp S s p k hGeom hP L hL hLU c‖ ≤
        B^p * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨B,hB,hbound⟩ := actual_original_chart_tensor_selected_cover_L2_norm_bound
    S hGeom s hP L hL hLU
  refine ⟨B,hB,?_⟩
  intro p k c
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  let mu := Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L
  let T := actualOriginalCoreCoefficientChartTensor S s p k c
  let old0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val 0
  let q := actualOriginalCoreCoefficientCoverLp S s p k hGeom hP L hL hLU c
  have h0 := actual_original_core_coefficient_chart_zero_jet_memLp S s p k c
  have hv : (fun z => q z) =ᵐ[mu]
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T.val T.property := by
    apply (actual_original_core_coefficient_cover_Lp_ae_sum S s p k hGeom hP L hL hLU c).trans
    filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
    exact (actual_original_core_coefficient_chart_selected_lift S s p k c (hLU hz)).symm
  have hh : eLpNorm (fun z => q z) 2 mu ≤ ENNReal.ofReal (B^p) * eLpNorm old0 2 S.measure := by
    rw [eLpNorm_congr_ae hv]
    exact hbound p T.val T.property h0
  have hp : 0 ≤ B^p := pow_nonneg (le_trans zero_le_one hB) p
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0.eLpNorm_ne_top) hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp] at hr
  change ‖q‖ ≤ B^p * ‖actualOriginalCoreCoefficientJetMap S p k c‖
  rw [Lp.norm_def]
  exact hr.trans (mul_le_mul_of_nonneg_left
    (actual_original_core_coefficient_chart_zero_jet_norm_le S s p k c) hp)

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_COEFFICIENT_COVER_NORM_FROM_SAME_FULL_JET_END"
#print axioms actual_original_core_coefficient_cover_norm_le

end ActualOriginalCoefficientCoverNorm


section ActualOriginalSourceCoefficientDense

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)

local notation "InputCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint k

def actualOriginalSourceCoefficientMap : (InputCore →₀ ℝ) →ₗ[ℝ] X :=
  Finsupp.linearCombination ℝ
    (fun a => IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a))

theorem actual_original_source_coefficient_single (a : InputCore) :
    actualOriginalSourceCoefficientMap S k SX hSX X IX (Finsupp.single a 1) =
      IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a) := by
  classical
  simp only [actualOriginalSourceCoefficientMap,Finsupp.linearCombination_single,one_smul]

theorem actual_original_source_coefficient_jet_value (c : InputCore →₀ ℝ) :
    (IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c) :
      ASDLinearization.SourceSpace S.measure k) = actualOriginalCoreCoefficientJetMap S 1 k c := by
  classical
  let P := SX.subtype.comp IX.toLinearMap
  have h : P (actualOriginalSourceCoefficientMap S k SX hSX X IX c) =
      Finsupp.linearCombination ℝ (fun a : InputCore =>
        P (IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a))) c := by
    simp only [actualOriginalSourceCoefficientMap,Finsupp.linearCombination_apply,Finsupp.sum,
      map_sum,map_smul]
  have hp (a : InputCore) : P (IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) =
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k a := by
    change (IX (IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) :
      ASDLinearization.SourceSpace S.measure k) = _
    rw [IX.apply_symm_apply]
    exact actual_original_core_in_source_submodule_value S k SX hSX a
  change (IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c) :
    ASDLinearization.SourceSpace S.measure k) = _ at h
  simpa only [hp,actualOriginalCoreCoefficientJetMap] using h

theorem actual_original_source_coefficient_denseRange :
    DenseRange (actualOriginalSourceCoefficientMap S k SX hSX X IX) := by
  have hd : DenseRange (fun a : InputCore =>
      IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) :=
    IX.symm.surjective.denseRange.comp
      (actual_original_core_in_source_submodule_denseRange S k SX hSX) IX.symm.continuous
  intro x
  apply closure_mono (s := Set.range (fun a : InputCore =>
      IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a))) ?_ (hd x)
  rintro y ⟨a,rfl⟩
  exact ⟨Finsupp.single a 1,actual_original_source_coefficient_single S k SX hSX X IX a⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_FINITE_COEFFICIENT_DENSE_MAP_AND_SAME_JET_END"
#print axioms actualOriginalSourceCoefficientMap
#print axioms actual_original_source_coefficient_single
#print axioms actual_original_source_coefficient_jet_value
#print axioms actual_original_source_coefficient_denseRange

end ActualOriginalSourceCoefficientDense


section ActualOriginalSourceCoverLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (s : Completion.Surface d)
variable (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)

local notation "InputCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint k
local notation "CoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

theorem actual_original_source_coefficient_cover_norm_le :
    ∃ C : ℝ, ∀ c : InputCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientCoverLp S s 1 k hGeom hP L hL hLU c‖ ≤
        C * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖ := by
  obtain ⟨B,hB,hbound⟩ := actual_original_core_coefficient_cover_norm_le S hGeom s hP L hL hLU
  refine ⟨B * ‖IX.toContinuousLinearMap‖,?_⟩
  intro c
  have hj : ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ =
      ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by
    rw [← actual_original_source_coefficient_jet_value S k SX hSX X IX c]
    rfl
  calc
    _ ≤ B * ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ := by simpa only [pow_one] using hbound 1 k c
    _ = B * ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by rw [hj]
    _ ≤ B * (‖IX.toContinuousLinearMap‖ * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖) :=
      mul_le_mul_of_nonneg_left (IX.toContinuousLinearMap.le_opNorm _) (le_trans zero_le_one hB)
    _ = _ := (mul_assoc _ _ _).symm

def actualOriginalSourceSelectedCoverLinear : X →L[ℝ] CoverLp :=
  (actualOriginalCoreCoefficientCoverLp S s 1 k hGeom hP L hL hLU).extendOfNorm
    (actualOriginalSourceCoefficientMap S k SX hSX X IX)

theorem actual_original_source_selected_cover_linear_coeff (c : InputCore →₀ ℝ) :
    actualOriginalSourceSelectedCoverLinear S k SX hSX hGeom s hP L hL hLU X IX
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) =
      actualOriginalCoreCoefficientCoverLp S s 1 k hGeom hP L hL hLU c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_source_coefficient_denseRange S k SX hSX X IX)
    (actual_original_source_coefficient_cover_norm_le S k SX hSX hGeom s hP L hL hLU X IX) c

theorem actual_original_source_selected_cover_linear_core (a : InputCore) :
    actualOriginalSourceSelectedCoverLinear S k SX hSX hGeom s hP L hL hLU X IX
      (IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) =
      actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU 1 k a := by
  have h := actual_original_source_selected_cover_linear_coeff S k SX hSX hGeom s hP L hL hLU X IX
    (Finsupp.single a 1)
  simpa only [actual_original_source_coefficient_single,actual_original_core_coefficient_cover_single] using h

theorem actual_original_source_selected_cover_linear_eq_literal_read :
    (actualOriginalSourceSelectedCoverLinear S k SX hSX hGeom s hP L hL hLU X IX : X → CoverLp) =
      actualOriginalSourceSelectedCoverRead S k SX hSX hGeom s hP L hL hLU X IX := by
  have hd : DenseRange (fun a : InputCore =>
      IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) :=
    IX.symm.surjective.denseRange.comp
      (actual_original_core_in_source_submodule_denseRange S k SX hSX) IX.symm.continuous
  obtain ⟨C,hC⟩ := actual_original_source_selected_cover_read_lipschitz
    S k SX hSX hGeom s hP L hL hLU X IX
  apply hd.equalizer
    (actualOriginalSourceSelectedCoverLinear S k SX hSX hGeom s hP L hL hLU X IX).continuous
    hC.continuous
  funext a
  change actualOriginalSourceSelectedCoverLinear S k SX hSX hGeom s hP L hL hLU X IX
      (IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) = _
  rw [actual_original_source_selected_cover_linear_core]
  symm
  apply actual_original_source_selected_cover_read_core_value S k SX hSX hGeom s hP L hL hLU X IX a
  rw [IX.apply_symm_apply]
  exact actual_original_core_in_source_submodule_value S k SX hSX a

run_cmd recordBoundary "ACTUAL_ORIGINAL_GIVEN_SOURCE_BOUNDED_LINEAR_COVER_READ_SAME_LITERAL_VALUES_END"
#print axioms actual_original_source_coefficient_cover_norm_le
#print axioms actualOriginalSourceSelectedCoverLinear
#print axioms actual_original_source_selected_cover_linear_coeff
#print axioms actual_original_source_selected_cover_linear_core
#print axioms actual_original_source_selected_cover_linear_eq_literal_read

end ActualOriginalSourceCoverLinear


section ActualOriginalCoreDerivativeLp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
variable (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (p k : ℕ) (hk : 1 ≤ k)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

def actualOriginalCoreSelectedCoverDerivativeLp (a : OriginalCore) (beta : Fin p → Fin 4) (i : Fin 4) :
    Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  (actual_raw_original_general_core_full_axis_first_derivative_L2 S hGeom hP s L hL hLU p k hk a beta i).toLp
    (fun z : Model 4 => fderiv ℝ
      (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) w
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)))
      z (EuclideanSpace.basisFun (Fin 4) ℝ i))

theorem actual_original_core_selected_cover_derivative_Lp_value
    (a : OriginalCore) (beta : Fin p → Fin 4) (i : Fin 4) :
    (fun z => actualOriginalCoreSelectedCoverDerivativeLp S hGeom s hP L hL hLU p k hk a beta i z) =ᵐ[CoverMeasure]
      (fun z : Model 4 => fderiv ℝ
        (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) w
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)))
        z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  exact (actual_raw_original_general_core_full_axis_first_derivative_L2
    S hGeom hP s L hL hLU p k hk a beta i).coeFn_toLp

def actualOriginalCoreCoefficientCoverDerivativeLp (beta : Fin p → Fin 4) (i : Fin 4) :
    (OriginalCore →₀ ℝ) →ₗ[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  Finsupp.linearCombination ℝ
    (fun a => actualOriginalCoreSelectedCoverDerivativeLp S hGeom s hP L hL hLU p k hk a beta i)

theorem actual_original_core_coefficient_cover_derivative_single
    (a : OriginalCore) (beta : Fin p → Fin 4) (i : Fin 4) :
    actualOriginalCoreCoefficientCoverDerivativeLp S hGeom s hP L hL hLU p k hk beta i
      (Finsupp.single a 1) =
      actualOriginalCoreSelectedCoverDerivativeLp S hGeom s hP L hL hLU p k hk a beta i := by
  classical
  simp only [actualOriginalCoreCoefficientCoverDerivativeLp,Finsupp.linearCombination_single,one_smul]

theorem actual_original_core_coefficient_cover_derivative_Lp_ae_sum
    (c : OriginalCore →₀ ℝ) (beta : Fin p → Fin 4) (i : Fin 4) :
    (fun z => actualOriginalCoreCoefficientCoverDerivativeLp S hGeom s hP L hL hLU p k hk beta i c z) =ᵐ[CoverMeasure]
      Finsupp.linearCombination ℝ (fun a : OriginalCore =>
        (fun z : Model 4 => fderiv ℝ
          (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) w
            (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)))
          z (EuclideanSpace.basisFun (Fin 4) ℝ i))) c := by
  have h := Lp.coeFn_linearCombination c (fun a : OriginalCore =>
    actualOriginalCoreSelectedCoverDerivativeLp S hGeom s hP L hL hLU p k hk a beta i)
  apply h.trans
  exact eventuallyEq_sum fun a _ =>
    (actual_original_core_selected_cover_derivative_Lp_value S hGeom s hP L hL hLU p k hk a beta i).const_smul (c a)

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_AND_FINITE_COEFFICIENT_COVER_FIRST_DERIVATIVE_LP_VALUES_END"
#print axioms actualOriginalCoreSelectedCoverDerivativeLp
#print axioms actual_original_core_selected_cover_derivative_Lp_value
#print axioms actualOriginalCoreCoefficientCoverDerivativeLp
#print axioms actual_original_core_coefficient_cover_derivative_single
#print axioms actual_original_core_coefficient_cover_derivative_Lp_ae_sum

end ActualOriginalCoreDerivativeLp


section ActualOriginalCoefficientSelectedDerivative

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)
local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

theorem actual_original_core_coefficient_chart_coordinate_derivative
    (c : OriginalCore →₀ ℝ) (beta : Fin p → Fin 4) (i : Fin 4)
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
      (actualOriginalCoreCoefficientChartTensor S s p k c).val
      (actualOriginalCoreCoefficientChartTensor S s p k c).property w
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) =
    Finsupp.linearCombination ℝ (fun a : OriginalCore =>
      (fun w : Model 4 => fderiv ℝ
        (fun y => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) y
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)))
        w (EuclideanSpace.basisFun (Fin 4) ℝ i))) c z := by
  classical
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  let v := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)
  let F (a : OriginalCore) := fun w =>
    originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) w v
  have hdiff (a : OriginalCore) : DifferentiableAt ℝ (F a) z := by
    have hc := (actualFixedTensorEvaluation p v).contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p a.val.val (a.property s))
    exact (hc.contDiffAt ((ASDGeometry.uniformizingSource_isOpen S.completion nu
      (S.atlas.charts s).chart).mem_nhds hz)).differentiableAt (by simp)
  have heq : (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
      (actualOriginalCoreCoefficientChartTensor S s p k c).val
      (actualOriginalCoreCoefficientChartTensor S s p k c).property w v) =ᶠ[𝓝 z]
      (fun w => ∑ a ∈ c.support, c a • F a w) := by
    filter_upwards [(ASDGeometry.uniformizingSource_isOpen S.completion nu
      (S.atlas.charts s).chart).mem_nhds hz] with w hw
    have h := congrArg (actualFixedTensorEvaluation p v)
      (actual_original_core_coefficient_chart_selected_lift S s p k c hw)
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
      Pi.smul_apply,map_sum,map_smul,actualFixedTensorEvaluation,ContinuousMultilinearMap.apply_apply,F] using h
  have hD : HasFDerivAt (fun w => ∑ a ∈ c.support, c a • F a w)
      (∑ a ∈ c.support, c a • fderiv ℝ (F a) z) z :=
    HasFDerivAt.fun_sum (fun a _ => (hdiff a).hasFDerivAt.const_smul (c a))
  rw [heq.fderiv_eq,hD.fderiv]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
    Pi.smul_apply,sum_apply,_root_.smul_apply,F,v]

variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (hk : 1 ≤ k)

theorem actual_original_core_coefficient_cover_derivative_Lp_value
    (c : OriginalCore →₀ ℝ) (beta : Fin p → Fin 4) (i : Fin 4) :
    (fun z => actualOriginalCoreCoefficientCoverDerivativeLp S hGeom s hP L hL hLU p k hk beta i c z) =ᵐ[
      Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))) L]
      (fun z => fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
        (actualOriginalCoreCoefficientChartTensor S s p k c).val
        (actualOriginalCoreCoefficientChartTensor S s p k c).property w
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  apply (actual_original_core_coefficient_cover_derivative_Lp_ae_sum
    S hGeom s hP L hL hLU p k hk c beta i).trans
  filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
  exact (actual_original_core_coefficient_chart_coordinate_derivative S s p k c beta i z (hLU hz)).symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_FINITE_COEFFICIENT_SELECTED_LIFT_ORDINARY_DERIVATIVE_VALUES_END"
#print axioms actual_original_core_coefficient_chart_coordinate_derivative
#print axioms actual_original_core_coefficient_cover_derivative_Lp_value

end ActualOriginalCoefficientSelectedDerivative


section ActualOriginalNativeSmoothLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ)

def actualOriginalNativeSmoothPredicate (T : ASDAdjoint.CovariantTensor S.bundle p) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T

theorem actual_original_native_smooth_add
    (T U : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : actualOriginalNativeSmoothPredicate S p T)
    (hU : actualOriginalNativeSmoothPredicate S p U) :
    actualOriginalNativeSmoothPredicate S p (T+U) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro q index
  apply ((hT q index).add (hU q index)).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).linear ℝ hz.2).1 _ _

theorem actual_original_native_smooth_const_smul
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : actualOriginalNativeSmoothPredicate S p T) (c : ℝ) :
    actualOriginalNativeSmoothPredicate S p (c • T) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro q index
  apply ((hT q index).const_smul c).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).linear ℝ hz.2).2 _ _

def actualOriginalNativeSmoothTensors : Submodule ℝ (ASDAdjoint.CovariantTensor S.bundle p) where
  carrier := actualOriginalNativeSmoothPredicate S p
  zero_mem' := by
    let _ := S.completion.ambientCharts
    let _ := S.completion.ambientManifold
    let _ := S.adjoint.fiberBundle
    let _ := S.adjoint.vectorBundle
    let _ := S.adjoint.smoothBundle
    intro q index
    apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => (0 : ASDAdjoint.AdjointModel)) _).congr
    intro z hz
    simp only [Pi.zero_apply,zero_apply]
    simpa only [Bundle.zeroSection] using congrArg (fun t : ASDGeometry.Complement S.completion ×
      ASDAdjoint.AdjointModel => t.2)
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).zeroSection ℝ hz.2)
  add_mem' := fun hT hU => actual_original_native_smooth_add S p _ _ hT hU
  smul_mem' := fun c _ hT => actual_original_native_smooth_const_smul S p _ hT c

variable (k : ℕ)
local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

def actualOriginalCoreCoefficientNativeSmoothTensor :
    (OriginalCore →₀ ℝ) →ₗ[ℝ] actualOriginalNativeSmoothTensors S p :=
  Finsupp.linearCombination ℝ (fun a => ⟨a.val.val,a.val.property.1⟩)

theorem actual_original_core_coefficient_native_smooth_tensor_value
    (s : Completion.Surface d) (c : OriginalCore →₀ ℝ) :
    (actualOriginalCoreCoefficientNativeSmoothTensor S p k c).val =
      (actualOriginalCoreCoefficientChartTensor S s p k c).val := by
  classical
  simp only [actualOriginalCoreCoefficientNativeSmoothTensor,actualOriginalCoreCoefficientChartTensor,
    Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul,
    actualOriginalCoreChartSmoothTensor]

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_SMOOTH_SUBMODULE_AND_SAME_COEFFICIENT_TENSOR_END"
#print axioms actualOriginalNativeSmoothPredicate
#print axioms actual_original_native_smooth_add
#print axioms actual_original_native_smooth_const_smul
#print axioms actualOriginalNativeSmoothTensors
#print axioms actualOriginalCoreCoefficientNativeSmoothTensor
#print axioms actual_original_core_coefficient_native_smooth_tensor_value

end ActualOriginalNativeSmoothLinear


section ActualOriginalNativeFirstJetLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ)

theorem actual_original_native_first_jet_add
    (T U : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : actualOriginalNativeSmoothPredicate S p T)
    (hU : actualOriginalNativeSmoothPredicate S p U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (q : ASDGeometry.Complement S.completion)
      (v : Fin (p+1) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val (T+U) 1 q v =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1 q v +
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val U 1 q v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro q v
  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion) :=
    fun i => FiberBundle.extend (Model 4) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) q :=
    fun i => FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt S.bundle S.adjoint T hT q Y hY
  have hUe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt S.bundle S.adjoint U hU q Y hY
  have hcov := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.add hTe hUe
  simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
    Pi.add_apply,_root_.add_apply]
  change S.nativeAdjoint.val ((fun x => T x (fun i => Y i x)) +
    (fun x => U x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [_root_.add_apply,Finset.sum_add_distrib]
  abel

theorem actual_original_native_first_jet_const_smul
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : actualOriginalNativeSmoothPredicate S p T) (c : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (q : ASDGeometry.Complement S.completion)
      (v : Fin (p+1) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val (c • T) 1 q v =
        c • CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1 q v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro q v
  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion) :=
    fun i => FiberBundle.extend (Model 4) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) q :=
    fun i => FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt S.bundle S.adjoint T hT q Y hY
  have hcov := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.smul_const c hTe
  simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
    Pi.smul_apply,_root_.smul_apply]
  change S.nativeAdjoint.val (c • (fun x => T x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [_root_.smul_apply,Finset.smul_sum,smul_sub]
  rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_FIRST_JET_LINEAR_ON_NATIVE_SMOOTH_TENSORS_END"
#print axioms actual_original_native_first_jet_add
#print axioms actual_original_native_first_jet_const_smul

end ActualOriginalNativeFirstJetLinear


section ActualOriginalNativeFirstJetLinearMap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ)

def actualOriginalNativeSmoothFirstJet : actualOriginalNativeSmoothTensors S p →ₗ[ℝ]
    ASDAdjoint.CovariantTensor S.bundle (p+1) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  refine {
    toFun := fun T => AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T.val T.property 1
    map_add' := ?_
    map_smul' := ?_ }
  · intro T U
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simpa only [AdjointHigherCovariantJets.smoothJetTensor_full_value,Submodule.coe_add,
      Pi.add_apply,_root_.add_apply] using
      actual_original_native_first_jet_add S p T.val U.val T.property U.property q v
  · intro c T
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simpa only [AdjointHigherCovariantJets.smoothJetTensor_full_value,Submodule.coe_smul,
      RingHom.id_apply,Pi.smul_apply,_root_.smul_apply] using
      actual_original_native_first_jet_const_smul S p T.val T.property c q v

theorem actual_original_native_first_jet_linear_readout
    (T : actualOriginalNativeSmoothTensors S p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ q : ASDGeometry.Complement S.completion,
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T.val 1 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (actualOriginalNativeSmoothFirstJet S p T q) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro q
  simpa only [one_smul] using! LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
    (fun _ => 1) T.val 1 q (actualOriginalNativeSmoothFirstJet S p T q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T.val T.property 1 q).symm

theorem actual_original_core_coefficient_chart_first_jet
    (s : Completion.Surface d) (k : ℕ)
    (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1)
      (actualOriginalCoreCoefficientChartTensor S s p k c).val 1 =
    Finsupp.linearCombination ℝ (fun a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val 1) c := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let T (a : Core) : actualOriginalNativeSmoothTensors S p := ⟨a.val.val,a.val.property.1⟩
  have hJ : actualOriginalNativeSmoothFirstJet S p (actualOriginalCoreCoefficientNativeSmoothTensor S p k c) =
      Finsupp.linearCombination ℝ (fun a : Core => actualOriginalNativeSmoothFirstJet S p (T a)) c := by
    simp only [actualOriginalCoreCoefficientNativeSmoothTensor,Finsupp.linearCombination_apply,
      Finsupp.sum,map_sum,map_smul,T]
    rfl
  rw [← actual_original_core_coefficient_native_smooth_tensor_value S p k s c]
  funext q
  have h := congrArg (fun W : ASDAdjoint.CovariantTensor S.bundle (p+1) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (W q)) hJ
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    map_sum,map_smul,← actual_original_native_first_jet_linear_readout,T] using h

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_FIRST_JET_LINEAR_MAP_AND_COEFFICIENT_OLD_JET_VALUE_END"
#print axioms actualOriginalNativeSmoothFirstJet
#print axioms actual_original_native_first_jet_linear_readout
#print axioms actual_original_core_coefficient_chart_first_jet

end ActualOriginalNativeFirstJetLinearMap


section ActualOriginalCoefficientNativeFirstControl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ)
local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

theorem actual_original_core_coefficient_jet_component_ae (c : OriginalCore →₀ ℝ) (j : Fin (k+1)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (fun q => (actualOriginalCoreCoefficientJetMap S p k c) j q) =ᵐ[S.measure]
      Finsupp.linearCombination ℝ (fun a : OriginalCore =>
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val) c := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let P := PiLp.projₗ (𝕜 := ℝ) 2
    (fun j : Fin (k+1) => Lp
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure) j
  have h : P (actualOriginalCoreCoefficientJetMap S p k c) =
      Finsupp.linearCombination ℝ (fun a : OriginalCore => P
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a)) c := by
    simp only [actualOriginalCoreCoefficientJetMap,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  have hp : (actualOriginalCoreCoefficientJetMap S p k c) j =
      Finsupp.linearCombination ℝ (fun a : OriginalCore =>
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a) j) c := by
    simpa only [P,PiLp.projₗ_apply] using h
  rw [hp]
  apply (Lp.coeFn_linearCombination c (fun a : OriginalCore =>
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k a) j)).trans
  exact eventuallyEq_sum fun a _ => (a.val.property.2 j).coeFn_toLp.const_smul (c a)

variable (s : Completion.Surface d) (hk : 1 ≤ k)

include hk

theorem actual_original_core_coefficient_chart_first_jet_ae (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (fun q => (actualOriginalCoreCoefficientJetMap S p k c) ⟨1,Nat.lt_succ_of_le hk⟩ q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1)
        (actualOriginalCoreCoefficientChartTensor S s p k c).val 1 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  apply (actual_original_core_coefficient_jet_component_ae S p k c ⟨1,Nat.lt_succ_of_le hk⟩).trans
  exact Filter.Eventually.of_forall fun q =>
    (congrFun (actual_original_core_coefficient_chart_first_jet S p s k c) q).symm

theorem actual_original_core_coefficient_chart_first_jet_memLp (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1)
      (actualOriginalCoreCoefficientChartTensor S s p k c).val 1) 2 S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  exact (memLp_congr_ae (actual_original_core_coefficient_chart_first_jet_ae S p k s hk c)).mp
    (Lp.memLp ((actualOriginalCoreCoefficientJetMap S p k c) ⟨1,Nat.lt_succ_of_le hk⟩))

theorem actual_original_core_coefficient_chart_first_jet_norm_le (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1)
      (actualOriginalCoreCoefficientChartTensor S s p k c).val 1) 2 S.measure).toReal ≤
      ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have hv := actual_original_core_coefficient_chart_first_jet_ae S p k s hk c
  have hn : ‖(actualOriginalCoreCoefficientJetMap S p k c) ⟨1,Nat.lt_succ_of_le hk⟩‖ =
      (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1)
        (actualOriginalCoreCoefficientChartTensor S s p k c).val 1) 2 S.measure).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hv]
  rw [← hn]
  exact PiLp.norm_apply_le (actualOriginalCoreCoefficientJetMap S p k c) ⟨1,Nat.lt_succ_of_le hk⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_COEFFICIENT_FIRST_NATIVE_JET_AE_L2_AND_FULL_JET_NORM_END"
#print axioms actual_original_core_coefficient_jet_component_ae
#print axioms actual_original_core_coefficient_chart_first_jet_ae
#print axioms actual_original_core_coefficient_chart_first_jet_memLp
#print axioms actual_original_core_coefficient_chart_first_jet_norm_le

end ActualOriginalCoefficientNativeFirstControl


section ActualOriginalAllJetCoverGlobalNorm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem actual_original_native_all_jet_of_zero (p j : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (0 : ASDAdjoint.CovariantTensor S.bundle p) j =
      (fun _ => 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  funext q
  exact actual_native_weighted_jet_zero_on_open ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
    (0 : ASDAdjoint.CovariantTensor S.bundle p) Set.univ isOpen_univ (fun _ _ => rfl) j q (Set.mem_univ _)

theorem actual_original_native_all_jet_cover_read_of_zero (s : Completion.Surface d) (p j : ℕ) :
    actualOriginalNativeWeightedJetCoverRead S s p j (0 : ASDAdjoint.CovariantTensor S.bundle p) =
      (fun _ => 0) := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  funext z
  unfold actualOriginalNativeWeightedJetCoverRead
  split
  · exact congrFun (actual_original_native_all_jet_of_zero S p j) _
  · rfl

theorem actual_original_native_all_jet_cover_eLpNorm_le_physical_global
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface d) (p j : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure →
    eLpNorm (actualOriginalNativeWeightedJetCoverRead S s p j T) 2
      (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))) ≤
      eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) 2 S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hAE
  let e := actualNativeNormalCoordinates S.completion (S.atlas.charts s).chart hP
  have hz : AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (0 : ASDAdjoint.CovariantTensor S.bundle p) j)
      (S.measure.restrict e.source) := by
    rw [actual_original_native_all_jet_of_zero]
    exact aestronglyMeasurable_const
  have he := actual_original_native_jet_full_cover_eLpNorm_eq_physical_chart S hGeom hP s p j T 0
    hAE.restrict hz
  simp only [actual_original_native_all_jet_cover_read_of_zero,
    actual_original_native_all_jet_of_zero,sub_zero] at he
  exact he.trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)

run_cmd recordBoundary "ACTUAL_ORIGINAL_ALL_NATIVE_JET_COVER_NORM_LE_GLOBAL_PHYSICAL_NORM_END"
#print axioms actual_original_native_all_jet_of_zero
#print axioms actual_original_native_all_jet_cover_read_of_zero
#print axioms actual_original_native_all_jet_cover_eLpNorm_le_physical_global

end ActualOriginalAllJetCoverGlobalNorm


section ActualOriginalChartDerivativeGlobalNorm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_chart_tensor_selected_cover_derivative_global_norm_bound
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (p : ℕ) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let muc := Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z))
    ∃ M B : ℝ, 1 ≤ M ∧ 1 ≤ B ∧ ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (_hTs : actualOriginalNativeSmoothPredicate S p T)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
      (_h0 : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T 0) 2 S.measure)
      (_h1 : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T 1) 2 S.measure)
      (beta : Fin p → Fin 4) (i : Fin 4),
      eLpNorm (fun z => fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT w
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (muc.restrict L) ≤
      ENNReal.ofReal M * (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 1) 2 S.measure +
        ENNReal.ofReal (B^p) * eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0) 2 S.measure) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  obtain ⟨M,hM,hder⟩ := actual_raw_general_tensor_cover_derivative_compact_bound S hGeom s hP p L hL hLU
  obtain ⟨B,hB,hval⟩ := actual_original_chart_tensor_selected_cover_L2_norm_bound S hGeom s hP L hL hLU
  refine ⟨M,B,hM,hB,?_⟩
  intro T hTs hT h0 h1 beta i
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  let muc := Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z))
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT
  let raw1 := actualOriginalNativeWeightedJetCoverRead S s p 1 T
  let old1 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) T 1
  let v := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)
  let df := fun z => fderiv ℝ (fun w => theta w v) z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hthetaAE : AEStronglyMeasurable theta (muc.restrict L) := by
    have hc : ContinuousOn theta L :=
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T hT).continuousOn.mono hLU
    exact hc.aestronglyMeasurable hL.isClosed.measurableSet
  have hrawAE : AEStronglyMeasurable raw1 (muc.restrict L) :=
    (actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart
      S hGeom hP s p 1 T h1.aestronglyMeasurable.restrict).restrict
  have hf : ContDiffOn ℝ ∞ (fun w => theta w v)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
    exact (actualFixedTensorEvaluation p v).contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T hT)
  have hdf : ContDiffOn ℝ ∞ df
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    (hf.fderiv_of_isOpen (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
      (by simp)).clm_apply contDiffOn_const
  have hdfAE : AEStronglyMeasurable df (muc.restrict L) :=
    (hdf.continuousOn.mono hLU).aestronglyMeasurable hL.isClosed.measurableSet
  have haxis : ∀ᵐ z ∂muc, ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using
      (withDensity_absolutelyContinuous (volume : Measure (Model 4))
        (fun z => ENNReal.ofReal (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))) actual_normal_coordinate_axis_volume_zero
  let g := fun z => ‖raw1 z‖ + ‖theta z‖
  have hpoint : ∀ᵐ z ∂muc.restrict L, ‖df z‖ ≤ M * ‖g z‖ := by
    filter_upwards [ae_restrict_of_ae haxis,ae_restrict_mem hL.isClosed.measurableSet] with z hz hzL
    have hzV : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
      rw [actual_off_axis_source_eq]
      exact ⟨hLU hzL,hz⟩
    let zV : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzV⟩
    have hh := hder T hTs hT zV hzL beta i
    have hr := actual_original_native_first_jet_linear_readout S p
      (⟨T,hTs⟩ : actualOriginalNativeSmoothTensors S p)
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart zV)
    change old1 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart zV) =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart zV) ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint T hTs 1
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart zV)) at hr
    rw [← hr] at hh
    have hraw : raw1 z = old1 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart zV) :=
      actual_original_native_weighted_jet_cover_read_at S s p 1 T zV
    change ‖df z‖ ≤ M * ‖‖raw1 z‖ + ‖theta z‖‖
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),hraw]
    exact hh
  have hg : eLpNorm g 2 (muc.restrict L) ≤ eLpNorm raw1 2 (muc.restrict L) +
      eLpNorm theta 2 (muc.restrict L) := by
    calc
      _ ≤ eLpNorm (fun z => ‖raw1 z‖) 2 (muc.restrict L) +
          eLpNorm (fun z => ‖theta z‖) 2 (muc.restrict L) := eLpNorm_add_le (by norm_num)
      _ = _ := by rw [eLpNorm_norm _ hrawAE,eLpNorm_norm _ hthetaAE]
  have hr : eLpNorm raw1 2 (muc.restrict L) ≤ eLpNorm old1 2 S.measure :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (actual_original_native_all_jet_cover_eLpNorm_le_physical_global S hGeom hP s p 1 T
        h1.aestronglyMeasurable)
  calc
    _ ≤ ENNReal.ofReal M * eLpNorm g 2 (muc.restrict L) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hdfAE hpoint 2
    _ ≤ ENNReal.ofReal M * (eLpNorm raw1 2 (muc.restrict L) + eLpNorm theta 2 (muc.restrict L)) :=
      mul_le_mul le_rfl hg zero_le zero_le
    _ ≤ _ := mul_le_mul le_rfl (add_le_add hr (hval p T hT h0)) zero_le zero_le

run_cmd recordBoundary "ACTUAL_ORIGINAL_CHART_ORDINARY_DERIVATIVE_GLOBAL_NATIVE_JET_L2_BOUND_END"
#print axioms actual_original_chart_tensor_selected_cover_derivative_global_norm_bound

end ActualOriginalChartDerivativeGlobalNorm


section ActualOriginalCoefficientDerivativeNorm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_core_coefficient_cover_derivative_norm_le
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (p : ℕ) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (hk : 1 ≤ k)
      (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k →₀ ℝ)
      (beta : Fin p → Fin 4) (i : Fin 4),
      ‖actualOriginalCoreCoefficientCoverDerivativeLp S hGeom s hP L hL hLU p k hk beta i c‖ ≤
        C * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨M,B,hM,hB,hbound⟩ := actual_original_chart_tensor_selected_cover_derivative_global_norm_bound
    S hGeom s hP p L hL hLU
  have hMn : 0 ≤ M := le_trans zero_le_one hM
  have hBp : 0 ≤ B^p := pow_nonneg (le_trans zero_le_one hB) p
  refine ⟨M*(1+B^p),mul_nonneg hMn (add_nonneg zero_le_one hBp),?_⟩
  intro k hk c beta i
  let T := actualOriginalCoreCoefficientChartTensor S s p k c
  have hTs : actualOriginalNativeSmoothPredicate S p T.val := by
    rw [← actual_original_core_coefficient_native_smooth_tensor_value S p k s c]
    exact (actualOriginalCoreCoefficientNativeSmoothTensor S p k c).property
  have h0 := actual_original_core_coefficient_chart_zero_jet_memLp S s p k c
  have h1 := actual_original_core_coefficient_chart_first_jet_memLp S p k s hk c
  let old0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) T.val 0
  let old1 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) T.val 1
  let mu := Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z))) L
  let df := fun z => fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T.val T.property w
    (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hh := hbound T.val hTs T.property h0 h1 beta i
  have ht : ENNReal.ofReal (B^p) * eLpNorm old0 2 S.measure ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0.eLpNorm_ne_top
  have hs : eLpNorm old1 2 S.measure + ENNReal.ofReal (B^p) * eLpNorm old0 2 S.measure ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top,ht⟩
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) hh
  change (eLpNorm df 2 mu).toReal ≤
    (ENNReal.ofReal M * (eLpNorm old1 2 S.measure +
      ENNReal.ofReal (B^p) * eLpNorm old0 2 S.measure)).toReal at hr
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hMn,
    ENNReal.toReal_add h1.eLpNorm_ne_top ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal hBp] at hr
  have hv := actual_original_core_coefficient_cover_derivative_Lp_value S s p k hGeom hP L hL hLU hk c beta i
  calc
    _ = (eLpNorm df 2 mu).toReal := by rw [Lp.norm_def,eLpNorm_congr_ae hv]
    _ ≤ M*((eLpNorm old1 2 S.measure).toReal + B^p*(eLpNorm old0 2 S.measure).toReal) := hr
    _ ≤ M*(‖actualOriginalCoreCoefficientJetMap S p k c‖ + B^p*‖actualOriginalCoreCoefficientJetMap S p k c‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (actual_original_core_coefficient_chart_first_jet_norm_le S p k s hk c)
        (mul_le_mul_of_nonneg_left (actual_original_core_coefficient_chart_zero_jet_norm_le S s p k c) hBp)) hMn
    _ = _ := by ring

run_cmd recordBoundary "ACTUAL_ORIGINAL_COEFFICIENT_ORDINARY_FIRST_DERIVATIVE_NORM_LE_SAME_FULL_JET_END"
#print axioms actual_original_core_coefficient_cover_derivative_norm_le

end ActualOriginalCoefficientDerivativeNorm


section ActualOriginalSourceDerivativeLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (s : Completion.Surface d)
variable (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (hk : 1 ≤ k) (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)

local notation "InputCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint k
local notation "CoverMeasure" => Measure.restrict (Measure.withDensity (volume : Measure (Model 4))
  (fun z => ENNReal.ofReal (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z))) L

theorem actual_original_source_coefficient_cover_derivative_norm_le (beta : Fin 1 → Fin 4) (i : Fin 4) :
    ∃ C : ℝ, ∀ c : InputCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientCoverDerivativeLp S hGeom s hP L hL hLU 1 k hk beta i c‖ ≤
        C * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖ := by
  obtain ⟨C,hC,hbound⟩ := actual_original_core_coefficient_cover_derivative_norm_le S hGeom s hP 1 L hL hLU
  refine ⟨C * ‖IX.toContinuousLinearMap‖,?_⟩
  intro c
  have hj : ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ =
      ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by
    rw [← actual_original_source_coefficient_jet_value S k SX hSX X IX c]
    rfl
  calc
    _ ≤ C * ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ := hbound k hk c beta i
    _ = C * ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by rw [hj]
    _ ≤ C * (‖IX.toContinuousLinearMap‖ * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖) :=
      mul_le_mul_of_nonneg_left (IX.toContinuousLinearMap.le_opNorm _) hC
    _ = _ := (mul_assoc _ _ _).symm

def actualOriginalSourceSelectedCoverDerivativeLinear (beta : Fin 1 → Fin 4) (i : Fin 4) :
    X →L[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  (actualOriginalCoreCoefficientCoverDerivativeLp S hGeom s hP L hL hLU 1 k hk beta i).extendOfNorm
    (actualOriginalSourceCoefficientMap S k SX hSX X IX)

theorem actual_original_source_selected_cover_derivative_linear_coeff
    (beta : Fin 1 → Fin 4) (i : Fin 4) (c : InputCore →₀ ℝ) :
    actualOriginalSourceSelectedCoverDerivativeLinear S k SX hSX hGeom s hP L hL hLU hk X IX beta i
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) =
      actualOriginalCoreCoefficientCoverDerivativeLp S hGeom s hP L hL hLU 1 k hk beta i c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_source_coefficient_denseRange S k SX hSX X IX)
    (actual_original_source_coefficient_cover_derivative_norm_le S k SX hSX hGeom s hP L hL hLU hk X IX beta i) c

theorem actual_original_source_selected_cover_derivative_linear_core
    (beta : Fin 1 → Fin 4) (i : Fin 4) (a : InputCore) :
    actualOriginalSourceSelectedCoverDerivativeLinear S k SX hSX hGeom s hP L hL hLU hk X IX beta i
      (IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) =
      actualOriginalCoreSelectedCoverDerivativeLp S hGeom s hP L hL hLU 1 k hk a beta i := by
  have h := actual_original_source_selected_cover_derivative_linear_coeff S k SX hSX hGeom s hP L hL hLU hk X IX
    beta i (Finsupp.single a 1)
  simpa only [actual_original_source_coefficient_single,actual_original_core_coefficient_cover_derivative_single] using h

theorem actual_original_source_selected_cover_derivative_linear_core_ae
    (beta : Fin 1 → Fin 4) (i : Fin 4) (a : InputCore) :
    (fun z => actualOriginalSourceSelectedCoverDerivativeLinear S k SX hSX hGeom s hP L hL hLU hk X IX beta i
      (IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX a)) z) =ᵐ[CoverMeasure]
      (fun z : Model 4 => fderiv ℝ
        (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1 a.val.val (a.property s) w
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)))
        z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  rw [actual_original_source_selected_cover_derivative_linear_core]
  exact actual_original_core_selected_cover_derivative_Lp_value S hGeom s hP L hL hLU 1 k hk a beta i

run_cmd recordBoundary "ACTUAL_ORIGINAL_GIVEN_SOURCE_BOUNDED_LINEAR_COVER_DERIVATIVE_AND_SAME_CORE_VALUES_END"
#print axioms actual_original_source_coefficient_cover_derivative_norm_le
#print axioms actualOriginalSourceSelectedCoverDerivativeLinear
#print axioms actual_original_source_selected_cover_derivative_linear_coeff
#print axioms actual_original_source_selected_cover_derivative_linear_core
#print axioms actual_original_source_selected_cover_derivative_linear_core_ae

end ActualOriginalSourceDerivativeLinear


end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
