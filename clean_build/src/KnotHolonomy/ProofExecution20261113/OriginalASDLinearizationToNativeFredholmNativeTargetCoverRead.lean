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


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich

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



































































































































































































set_option maxHeartbeats 500000



























































































section ActualAllOrderCoefficientNativeZeroL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_all_order_coefficient_native_zero_L2_control
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (s : Completion.Surface d)
    (j : Fin (k+1))
    (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let T := actualOriginalCoreCoefficientNativeSmoothTensor S p k c
    let W := (actualOriginalNativeSmoothJetLinear S p j.val T).val
    let V0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) W 0
    MemLp V0 2 S.measure ∧
      (eLpNorm V0 2 S.measure).toReal ≤ ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let T := actualOriginalCoreCoefficientNativeSmoothTensor S p k c
  let W := (actualOriginalNativeSmoothJetLinear S p j.val T).val
  have h0 : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) W 0 =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoreCoefficientChartTensor S s p k c).val j.val := by
    funext q
    rw [actual_original_native_higher_jet_zero_readout,
      actual_original_core_coefficient_native_smooth_tensor_value S p k s c]
  dsimp only
  rw [h0]
  exact actual_original_core_coefficient_chart_higher_jet_L2_control S p k s j c

run_cmd recordBoundary "ACTUAL_ORIGINAL_COEFFICIENT_ALL_ORDERS_INCLUDING_TOP_NATIVE_ZERO_L2_CONTROL_END"
#print axioms actual_original_all_order_coefficient_native_zero_L2_control

end ActualAllOrderCoefficientNativeZeroL2









section ActualAllOrderCoefficientChartCoverL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_all_order_coefficient_chart_cover_L2_control
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (j : Fin (k+1))
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let mu := Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z))) L
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k →₀ ℝ,
      let Hc := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j.val s c
      let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank p j.val) Hc.val Hc.property
      MemLp theta 2 mu ∧ (eLpNorm theta 2 mu).toReal ≤
        B^(CovariantSobolev.tensorRank p j.val) * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  obtain ⟨B,hB,hbound⟩ := actual_original_chart_tensor_selected_cover_L2_norm_bound S hGeom s hP L hL hLU
  refine ⟨B,hB,?_⟩
  intro c
  let Hc := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j.val s c
  have hc := actual_original_all_order_coefficient_native_zero_L2_control S p k s j c
  have h0 : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 0) 2 S.measure := hc.1
  have hn : (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 0) 2 S.measure).toReal ≤
      ‖actualOriginalCoreCoefficientJetMap S p k c‖ := hc.2
  have hm := actual_original_chart_cover_memLp_of_native_zero S hGeom s hP L hL hLU
    (CovariantSobolev.tensorRank p j.val) Hc.val Hc.property h0
  have hb := hbound (CovariantSobolev.tensorRank p j.val) Hc.val Hc.property h0
  have ht := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0.eLpNorm_lt_top).ne hb
  have hBp : 0 ≤ B^(CovariantSobolev.tensorRank p j.val) := pow_nonneg (le_trans zero_le_one hB) _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hBp] at ht
  exact ⟨hm,ht.trans (mul_le_mul_of_nonneg_left hn hBp)⟩


#print axioms actual_original_all_order_coefficient_chart_cover_L2_control
end ActualAllOrderCoefficientChartCoverL2









section ActualAllOrderCoefficientCoverLpLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (hGeom : S.GeometryConditions)
variable (hP : Nonempty (ASDGeometry.Complement S.completion)) (j : Fin (k+1))
variable (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "HigherFiber" => ContinuousMultilinearMap ℝ
  (fun _ : Fin (CovariantSobolev.tensorRank p j.val) => Model 4) ASDAdjoint.AdjointModel
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L
local notation "HigherChart" c:max => actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j.val s c
local notation "HigherLift" c:max => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
  (CovariantSobolev.tensorRank p j.val) (Subtype.val (HigherChart c)) (Subtype.property (HigherChart c))

include hL hLU in
theorem actual_original_all_order_coefficient_cover_memLp (c : OriginalCore →₀ ℝ) :
    MemLp (HigherLift c) 2 CoverMeasure := by
  obtain ⟨B,hB,hbound⟩ := actual_original_all_order_coefficient_chart_cover_L2_control
    S p k hGeom hP j s L hL hLU
  exact (hbound c).1

def actualOriginalCoreCoefficientAllOrderCoverLp : (OriginalCore →₀ ℝ) →ₗ[ℝ] Lp HigherFiber 2 CoverMeasure := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  let hm := actual_original_all_order_coefficient_cover_memLp S p k hGeom hP j s L hL hLU
  let f (c : OriginalCore →₀ ℝ) : Lp HigherFiber 2 CoverMeasure := (hm c).toLp (HigherLift c)
  have hv (c : OriginalCore →₀ ℝ) : (fun z => f c z) =ᵐ[CoverMeasure] HigherLift c :=
    (hm c).coeFn_toLp
  let Q := (originalFullCoverTensorRead S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank p j.val)).comp
      (actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j.val s)
  refine { toFun := f, map_add' := ?_, map_smul' := ?_ }
  · intro c d
    apply Lp.ext
    filter_upwards [hv (c+d),hv c,hv d,Lp.coeFn_add (f c) (f d),
      ae_restrict_mem hL.isClosed.measurableSet] with z hcd hc hd hadd hz
    rw [hcd,hadd]
    change (HigherLift (c+d)) z = f c z + f d z
    rw [hc,hd]
    have h := congrArg (fun F : C(ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
      HigherFiber) => F ⟨z,hLU hz⟩) (Q.map_add c d)
    exact h
  · intro r c
    apply Lp.ext
    filter_upwards [hv (r • c),hv c,Lp.coeFn_smul r (f c),
      ae_restrict_mem hL.isClosed.measurableSet] with z hrc hc hsmul hz
    change f (r • c) z = (r • f c) z
    rw [hrc,hsmul]
    change (HigherLift (r • c)) z = r • f c z
    rw [hc]
    have h := congrArg (fun F : C(ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
      HigherFiber) => F ⟨z,hLU hz⟩) (Q.map_smul r c)
    exact h

theorem actual_original_all_order_coefficient_cover_Lp_value (c : OriginalCore →₀ ℝ) :
    (fun z => actualOriginalCoreCoefficientAllOrderCoverLp S p k hGeom hP j s L hL hLU c z)
      =ᵐ[CoverMeasure] HigherLift c := by
  exact (actual_original_all_order_coefficient_cover_memLp S p k hGeom hP j s L hL hLU c).coeFn_toLp

theorem actual_original_all_order_coefficient_cover_Lp_norm_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c : OriginalCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientAllOrderCoverLp S p k hGeom hP j s L hL hLU c‖ ≤
        B^(CovariantSobolev.tensorRank p j.val) * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  obtain ⟨B,hB,hbound⟩ := actual_original_all_order_coefficient_chart_cover_L2_control
    S p k hGeom hP j s L hL hLU
  refine ⟨B,hB,?_⟩
  intro c
  rw [Lp.norm_def,eLpNorm_congr_ae
    (actual_original_all_order_coefficient_cover_Lp_value S p k hGeom hP j s L hL hLU c)]
  exact (hbound c).2

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_COEFFICIENT_COVER_LP_LINEAR_SAME_LIFT_AND_FULL_SOURCE_JET_BOUND_END"
#print axioms actual_original_all_order_coefficient_cover_memLp
#print axioms actualOriginalCoreCoefficientAllOrderCoverLp
#print axioms actual_original_all_order_coefficient_cover_Lp_value
#print axioms actual_original_all_order_coefficient_cover_Lp_norm_le

end ActualAllOrderCoefficientCoverLpLinear









section ActualOriginalSourceAllOrderCoverLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : Fin (k+1)) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)

local notation "InputCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint k
local notation "CoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j.val) => Model 4)
    ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

theorem actual_original_source_all_order_coefficient_cover_norm_le :
    ∃ C : ℝ, ∀ c : InputCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientAllOrderCoverLp S 1 k hGeom hP j s L hL hLU c‖ ≤
        C * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖ := by
  obtain ⟨B,hB,hbound⟩ := actual_original_all_order_coefficient_cover_Lp_norm_le
    S 1 k hGeom hP j s L hL hLU
  refine ⟨B^(CovariantSobolev.tensorRank 1 j.val) * ‖IX.toContinuousLinearMap‖,?_⟩
  intro c
  have hjv : ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ =
      ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by
    rw [← actual_original_source_coefficient_jet_value S k SX hSX X IX c]
    rfl
  calc
    _ ≤ B^(CovariantSobolev.tensorRank 1 j.val) * ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ := hbound c
    _ = B^(CovariantSobolev.tensorRank 1 j.val) *
        ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by rw [hjv]
    _ ≤ B^(CovariantSobolev.tensorRank 1 j.val) *
        (‖IX.toContinuousLinearMap‖ * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖) :=
      mul_le_mul_of_nonneg_left (IX.toContinuousLinearMap.le_opNorm _)
        (pow_nonneg (le_trans zero_le_one hB) _)
    _ = _ := (mul_assoc _ _ _).symm

def actualOriginalSourceAllOrderSelectedCoverLinear : X →L[ℝ] CoverLp :=
  (actualOriginalCoreCoefficientAllOrderCoverLp S 1 k hGeom hP j s L hL hLU).extendOfNorm
    (actualOriginalSourceCoefficientMap S k SX hSX X IX)

theorem actual_original_source_all_order_selected_cover_linear_coeff (c : InputCore →₀ ℝ) :
    actualOriginalSourceAllOrderSelectedCoverLinear S k SX hSX hGeom hP j s L hL hLU X IX
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) =
      actualOriginalCoreCoefficientAllOrderCoverLp S 1 k hGeom hP j s L hL hLU c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_source_coefficient_denseRange S k SX hSX X IX)
    (actual_original_source_all_order_coefficient_cover_norm_le
      S k SX hSX hGeom hP j s L hL hLU X IX) c

theorem actual_original_source_all_order_selected_cover_linear_coeff_value (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalSourceAllOrderSelectedCoverLinear S k SX hSX hGeom hP j s L hL hLU X IX
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[
        Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
          (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z))) L]
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j.val)
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j.val s c).val
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j.val s c).property := by
  rw [actual_original_source_all_order_selected_cover_linear_coeff]
  exact actual_original_all_order_coefficient_cover_Lp_value S 1 k hGeom hP j s L hL hLU c

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_HIGHER_SELECTED_COVER_CLM_DENSE_COEFFICIENT_SAME_LIFT_END"
#print axioms actual_original_source_all_order_coefficient_cover_norm_le
#print axioms actualOriginalSourceAllOrderSelectedCoverLinear
#print axioms actual_original_source_all_order_selected_cover_linear_coeff
#print axioms actual_original_source_all_order_selected_cover_linear_coeff_value

end ActualOriginalSourceAllOrderCoverLinear









section ActualAllOrderAndLowerCoverReadEquality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_source_all_order_cover_eq_lower
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX) :
    actualOriginalSourceAllOrderSelectedCoverLinear S k SX hSX hGeom hP
      ⟨j,Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ s L hL hLU X IX =
    actualOriginalSourceHigherSelectedCoverLinear S k SX hSX hGeom hP j hj s L hL hLU X IX := by
  let a : Fin (k+1) := ⟨j,Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩
  let f := actualOriginalSourceAllOrderSelectedCoverLinear S k SX hSX hGeom hP a s L hL hLU X IX
  let g := actualOriginalSourceHigherSelectedCoverLinear S k SX hSX hGeom hP j hj s L hL hLU X IX
  have hcoeff (c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint k →₀ ℝ) :
      f (actualOriginalSourceCoefficientMap S k SX hSX X IX c) =
        g (actualOriginalSourceCoefficientMap S k SX hSX X IX c) := by
    apply Lp.ext
    exact (actual_original_source_all_order_selected_cover_linear_coeff_value
      S k SX hSX hGeom hP a s L hL hLU X IX c).trans
      (actual_original_source_higher_selected_cover_linear_coeff_value
        S k SX hSX hGeom hP j hj s L hL hLU X IX c).symm
  have heq : (f : X → _) = (g : X → _) :=
    (actual_original_source_coefficient_denseRange S k SX hSX X IX).equalizer
      f.continuous g.continuous (funext hcoeff)
  apply ContinuousLinearMap.ext
  intro x
  exact congrFun heq x

run_cmd recordBoundary "ACTUAL_ORIGINAL_ALL_ORDER_AND_LOWER_H1_COVER_READS_ARE_SAME_CLM_END"
#print axioms actual_original_source_all_order_cover_eq_lower

end ActualAllOrderAndLowerCoverReadEquality











section ActualFullSourceSelectedFirstJetRecipe

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_selected_first_jet_full_source_recipe
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (p : ℕ) (T : actualOriginalNativeSmoothTensors S p)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T.val)
        (hW : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) (p+1)
          (actualOriginalNativeSmoothFirstJetLift S p T).val),
        Set.EqOn
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (p+1)
            (actualOriginalNativeSmoothFirstJetLift S p T).val hW)
          (actualOriginalCoverFirstJetTensor S hGeom s p B
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T.val hT))
          (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hraw⟩ := actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  refine ⟨B,hB,?_⟩
  intro p T hT hW
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedSpace
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource S.completion nu C.chart
  let W := actualOriginalNativeSmoothFirstJetLift S p T
  let theta := originalOrbifoldTensorLift S.bundle C p T.val hT
  let f := originalOrbifoldTensorLift S.bundle C (p+1) W.val hW
  let g := actualOriginalCoverFirstJetTensor S hGeom s p B theta
  have hf : ContinuousOn f U :=
    (original_orbifold_tensor_lift_smooth S.bundle C (p+1) W.val hW).continuousOn
  have hg : ContinuousOn g U :=
    (actual_original_cover_first_jet_tensor_contDiffOn S hGeom s p B hB.1 theta
      (original_orbifold_tensor_lift_smooth S.bundle C p T.val hT)).continuousOn
  have heq : Set.EqOn f g (ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart) := by
    intro z hz
    let Z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart := ⟨z,hz⟩
    have hv : actualOriginalNativeTensorRawCoverRead S.bundle C (p+1) W.val z = f z :=
      actual_original_native_tensor_raw_cover_read_eq_selected_lift S.bundle C (p+1) W.val hW Z
    have hh := hraw p T.val T.property hT Z
    change actualOriginalNativeTensorRawCoverRead S.bundle C (p+1) W.val z = g z at hh
    exact hv.symm.trans hh
  exact heq.of_subset_closure hf hg (fun _ hz => hz.1)
    (actual_full_source_subset_closure_off_axis nu C.chart)

run_cmd recordBoundary "ACTUAL_ORIGINAL_SELECTED_FIRST_JET_SAME_B_RECIPE_ON_FULL_SOURCE_INCLUDING_AXIS_END"
#print axioms actual_original_selected_first_jet_full_source_recipe

end ActualFullSourceSelectedFirstJetRecipe










section ActualHigherCoefficientFullCovariantRecipe

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_higher_coefficient_full_covariant_recipe
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (p k j : ℕ)
        (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k →₀ ℝ),
        let Tj := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c
        let Tnext := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP (j+1) s c
        Set.EqOn
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
            (CovariantSobolev.tensorRank p (j+1)) Tnext.val Tnext.property)
          (actualOriginalCoverFirstJetTensor S hGeom s (CovariantSobolev.tensorRank p j) B
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
              (CovariantSobolev.tensorRank p j) Tj.val Tj.property))
          (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hrecipe⟩ := actual_original_selected_first_jet_full_source_recipe S hGeom s hP
  refine ⟨B,hB,?_⟩
  intro p k j c
  exact hrecipe (CovariantSobolev.tensorRank p j)
    (actualOriginalNativeSmoothJetLinear S p j (actualOriginalCoreCoefficientNativeSmoothTensor S p k c))
    (actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c).property
    (actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP (j+1) s c).property

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_COEFFICIENT_JETS_SAME_B_COVARIANT_RECIPE_ON_FULL_AXIS_CHART_END"
#print axioms actual_original_higher_coefficient_full_covariant_recipe

end ActualHigherCoefficientFullCovariantRecipe











section ActualOriginalTargetCoreWitnesses

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)

abbrev actualOriginalTargetCore :=
  {v : ASDLinearization.TargetSpace S.measure k // v ∈ ASDLinearization.TargetCoreSet
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint k}

def actualOriginalTargetCoreScalar (a : actualOriginalTargetCore S k) :
    ASDLinearization.ScalarCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k := (a.property).choose

def actualOriginalTargetCoreTwoForm (a : actualOriginalTargetCore S k) :
    ASDLinearization.TwoFormCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k := (a.property).choose_spec.choose

def actualOriginalTargetCoreTwoFormField (a : actualOriginalTargetCore S k) :
    ASDClosedGraph.TwoForm S.bundle := (a.property).choose_spec.choose_spec.choose

theorem actual_original_target_core_jet_value (a : actualOriginalTargetCore S k) :
    a.val = WithLp.toLp 2
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (k-1) (actualOriginalTargetCoreScalar S k a),
       ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (k-1) (actualOriginalTargetCoreTwoForm S k a)) :=
  (a.property).choose_spec.choose_spec.choose_spec.1

theorem actual_original_target_core_two_form_value_and_self_dual (a : actualOriginalTargetCore S k) :
    ∀ q, (actualOriginalTargetCoreTwoForm S k a).val.val q =
        (actualOriginalTargetCoreTwoFormField S k a q).toContinuousMultilinearMap ∧
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (actualOriginalTargetCoreTwoFormField S k a q) = actualOriginalTargetCoreTwoFormField S k a q :=
  (a.property).choose_spec.choose_spec.choose_spec.2

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_CORE_SAME_SCALAR_TWO_FORM_JETS_AND_SELF_DUAL_FIELD_WITNESSES_END"
#print axioms actualOriginalTargetCore
#print axioms actualOriginalTargetCoreScalar
#print axioms actualOriginalTargetCoreTwoForm
#print axioms actualOriginalTargetCoreTwoFormField
#print axioms actual_original_target_core_jet_value
#print axioms actual_original_target_core_two_form_value_and_self_dual

end ActualOriginalTargetCoreWitnesses









section ActualOriginalTargetCoefficientDense

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)

def actualOriginalCoreInTargetSubmodule (a : actualOriginalTargetCore S k) : TY :=
  ⟨a.val,by
    change a.val ∈ (TY : Set (ASDLinearization.TargetSpace S.measure k))
    rw [hTY]
    exact subset_closure a.property⟩

theorem actual_original_core_in_target_submodule_value (a : actualOriginalTargetCore S k) :
    (actualOriginalCoreInTargetSubmodule S k TY hTY a : ASDLinearization.TargetSpace S.measure k) =
      a.val := rfl

theorem actual_original_core_in_target_submodule_denseRange :
    DenseRange (actualOriginalCoreInTargetSubmodule S k TY hTY) := by
  intro x
  rw [closure_subtype,←Set.range_comp]
  have hx : (x : ASDLinearization.TargetSpace S.measure k) ∈
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k := by
    rw [←hTY]
    exact x.property
  have hrange : Set.range (fun a : actualOriginalTargetCore S k => a.val) =
      ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact a.property
    · intro hv
      exact ⟨⟨v,hv⟩,rfl⟩
  change (x : ASDLinearization.TargetSpace S.measure k) ∈
    closure (Set.range (fun a : actualOriginalTargetCore S k => a.val))
  rw [hrange]
  exact hx

variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)

def actualOriginalTargetCoefficientMap : (actualOriginalTargetCore S k →₀ ℝ) →ₗ[ℝ] Y :=
  Finsupp.linearCombination ℝ (fun a => IY.symm (actualOriginalCoreInTargetSubmodule S k TY hTY a))

theorem actual_original_target_coefficient_single (a : actualOriginalTargetCore S k) :
    actualOriginalTargetCoefficientMap S k TY hTY Y IY (Finsupp.single a 1) =
      IY.symm (actualOriginalCoreInTargetSubmodule S k TY hTY a) := by
  classical
  simp only [actualOriginalTargetCoefficientMap,Finsupp.linearCombination_single,one_smul]

theorem actual_original_target_coefficient_jet_value (c : actualOriginalTargetCore S k →₀ ℝ) :
    (IY (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) :
      ASDLinearization.TargetSpace S.measure k) = Finsupp.linearCombination ℝ (fun a => a.val) c := by
  classical
  let P := TY.subtype.comp IY.toLinearMap
  have h : P (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) =
      Finsupp.linearCombination ℝ
        (fun a : actualOriginalTargetCore S k =>
          P (IY.symm (actualOriginalCoreInTargetSubmodule S k TY hTY a))) c := by
    simp only [actualOriginalTargetCoefficientMap,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  have hp (a : actualOriginalTargetCore S k) :
      P (IY.symm (actualOriginalCoreInTargetSubmodule S k TY hTY a)) = a.val := by
    change (IY (IY.symm (actualOriginalCoreInTargetSubmodule S k TY hTY a)) :
      ASDLinearization.TargetSpace S.measure k) = _
    rw [IY.apply_symm_apply]
    rfl
  change (IY (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) :
    ASDLinearization.TargetSpace S.measure k) = _ at h
  simpa only [hp] using h

theorem actual_original_target_coefficient_denseRange :
    DenseRange (actualOriginalTargetCoefficientMap S k TY hTY Y IY) := by
  have hd : DenseRange (fun a : actualOriginalTargetCore S k =>
      IY.symm (actualOriginalCoreInTargetSubmodule S k TY hTY a)) :=
    IY.symm.surjective.denseRange.comp
      (actual_original_core_in_target_submodule_denseRange S k TY hTY) IY.symm.continuous
  intro y
  apply closure_mono (s := Set.range (fun a : actualOriginalTargetCore S k =>
    IY.symm (actualOriginalCoreInTargetSubmodule S k TY hTY a))) ?_ (hd y)
  rintro z ⟨a,rfl⟩
  exact ⟨Finsupp.single a 1,actual_original_target_coefficient_single S k TY hTY Y IY a⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_CORE_AND_FINITE_COEFFICIENTS_DENSE_IN_SAME_TARGET_WITH_SAME_JOINT_JET_VALUES_END"
#print axioms actualOriginalCoreInTargetSubmodule
#print axioms actual_original_core_in_target_submodule_value
#print axioms actual_original_core_in_target_submodule_denseRange
#print axioms actualOriginalTargetCoefficientMap
#print axioms actual_original_target_coefficient_single
#print axioms actual_original_target_coefficient_jet_value
#print axioms actual_original_target_coefficient_denseRange

end ActualOriginalTargetCoefficientDense











section ActualOriginalTargetJetProjections

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)

def actualOriginalTargetScalarJetProjection :
    ASDLinearization.TargetSpace S.measure k →L[ℝ] ASDDomains.JetSpace S.measure 0 (k-1) := by
  let P : ASDLinearization.TargetSpace S.measure k →ₗ[ℝ] ASDDomains.JetSpace S.measure 0 (k-1) := {
    toFun := fun v => (WithLp.ofLp v).1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact P.mkContinuous 1 (fun v => by
    change ‖(WithLp.ofLp v).1‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact WithLp.norm_fst_le _ v)

def actualOriginalTargetTwoFormJetProjection :
    ASDLinearization.TargetSpace S.measure k →L[ℝ] ASDDomains.JetSpace S.measure 2 (k-1) := by
  let P : ASDLinearization.TargetSpace S.measure k →ₗ[ℝ] ASDDomains.JetSpace S.measure 2 (k-1) := {
    toFun := fun v => (WithLp.ofLp v).2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact P.mkContinuous 1 (fun v => by
    change ‖(WithLp.ofLp v).2‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact WithLp.norm_snd_le _ v)

theorem actual_original_target_scalar_jet_projection_value (v : ASDLinearization.TargetSpace S.measure k) :
    actualOriginalTargetScalarJetProjection S k v = (WithLp.ofLp v).1 := rfl

theorem actual_original_target_two_form_jet_projection_value (v : ASDLinearization.TargetSpace S.measure k) :
    actualOriginalTargetTwoFormJetProjection S k v = (WithLp.ofLp v).2 := rfl

theorem actual_original_target_scalar_jet_projection_norm_le (v : ASDLinearization.TargetSpace S.measure k) :
    ‖actualOriginalTargetScalarJetProjection S k v‖ ≤ ‖v‖ := WithLp.norm_fst_le _ v

theorem actual_original_target_two_form_jet_projection_norm_le (v : ASDLinearization.TargetSpace S.measure k) :
    ‖actualOriginalTargetTwoFormJetProjection S k v‖ ≤ ‖v‖ := WithLp.norm_snd_le _ v

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_AND_TWO_FORM_JET_CONTINUOUS_PROJECTIONS_NORM_CONTROL_END"
#print axioms actualOriginalTargetScalarJetProjection
#print axioms actualOriginalTargetTwoFormJetProjection
#print axioms actual_original_target_scalar_jet_projection_value
#print axioms actual_original_target_two_form_jet_projection_value
#print axioms actual_original_target_scalar_jet_projection_norm_le
#print axioms actual_original_target_two_form_jet_projection_norm_le

end ActualOriginalTargetJetProjections









section ActualOriginalTargetScalarTwoCoefficientControl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)

def actualOriginalTargetScalarCoefficientMap : (actualOriginalTargetCore S k →₀ ℝ) →ₗ[ℝ]
    (ASDLinearization.ScalarCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k →₀ ℝ) := by
  classical
  exact Finsupp.linearCombination ℝ (fun a => Finsupp.single (actualOriginalTargetCoreScalar S k a) 1)

def actualOriginalTargetTwoFormCoefficientMap : (actualOriginalTargetCore S k →₀ ℝ) →ₗ[ℝ]
    (ASDLinearization.TwoFormCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k →₀ ℝ) := by
  classical
  exact Finsupp.linearCombination ℝ (fun a => Finsupp.single (actualOriginalTargetCoreTwoForm S k a) 1)

variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (IY : Y ≃L[ℝ] TY)

theorem actual_original_target_scalar_coefficient_jet_eq_projection (c : actualOriginalTargetCore S k →₀ ℝ) :
    actualOriginalCoreCoefficientJetMap S 0 (k-1) (actualOriginalTargetScalarCoefficientMap S k c) =
      actualOriginalTargetScalarJetProjection S k
        (IY (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) :
          ASDLinearization.TargetSpace S.measure k) := by
  classical
  rw [actual_original_target_coefficient_jet_value]
  have hp (a : actualOriginalTargetCore S k) :
      actualOriginalTargetScalarJetProjection S k a.val =
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 (k-1) (actualOriginalTargetCoreScalar S k a) := by
    rw [actual_original_target_core_jet_value]
    rfl
  simp only [actualOriginalTargetScalarCoefficientMap,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_smul,actual_original_core_coefficient_jet_single,hp]

theorem actual_original_target_two_form_coefficient_jet_eq_projection (c : actualOriginalTargetCore S k →₀ ℝ) :
    actualOriginalCoreCoefficientJetMap S 2 (k-1) (actualOriginalTargetTwoFormCoefficientMap S k c) =
      actualOriginalTargetTwoFormJetProjection S k
        (IY (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) :
          ASDLinearization.TargetSpace S.measure k) := by
  classical
  rw [actual_original_target_coefficient_jet_value]
  have hp (a : actualOriginalTargetCore S k) :
      actualOriginalTargetTwoFormJetProjection S k a.val =
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (k-1) (actualOriginalTargetCoreTwoForm S k a) := by
    rw [actual_original_target_core_jet_value]
    rfl
  simp only [actualOriginalTargetTwoFormCoefficientMap,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_smul,actual_original_core_coefficient_jet_single,hp]

theorem actual_original_target_scalar_coefficient_jet_norm_le (c : actualOriginalTargetCore S k →₀ ℝ) :
    ‖actualOriginalCoreCoefficientJetMap S 0 (k-1) (actualOriginalTargetScalarCoefficientMap S k c)‖ ≤
      ‖IY.toContinuousLinearMap‖ * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖ := by
  rw [actual_original_target_scalar_coefficient_jet_eq_projection S k TY hTY Y IY c]
  exact (actual_original_target_scalar_jet_projection_norm_le S k _).trans
    (IY.toContinuousLinearMap.le_opNorm _)

theorem actual_original_target_two_form_coefficient_jet_norm_le (c : actualOriginalTargetCore S k →₀ ℝ) :
    ‖actualOriginalCoreCoefficientJetMap S 2 (k-1) (actualOriginalTargetTwoFormCoefficientMap S k c)‖ ≤
      ‖IY.toContinuousLinearMap‖ * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖ := by
  rw [actual_original_target_two_form_coefficient_jet_eq_projection S k TY hTY Y IY c]
  exact (actual_original_target_two_form_jet_projection_norm_le S k _).trans
    (IY.toContinuousLinearMap.le_opNorm _)

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_TWO_COEFFICIENT_JETS_ARE_SAME_JOINT_PROJECTIONS_AND_TARGET_NORM_CONTROL_END"
#print axioms actualOriginalTargetScalarCoefficientMap
#print axioms actualOriginalTargetTwoFormCoefficientMap
#print axioms actual_original_target_scalar_coefficient_jet_eq_projection
#print axioms actual_original_target_two_form_coefficient_jet_eq_projection
#print axioms actual_original_target_scalar_coefficient_jet_norm_le
#print axioms actual_original_target_two_form_coefficient_jet_norm_le

end ActualOriginalTargetScalarTwoCoefficientControl











section ActualOriginalTargetScalarAllOrderCoverLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : Fin ((k-1)+1)) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (IY : Y ≃L[ℝ] TY)

local notation "CoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 0 j.val) => Model 4)
    ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

def actualOriginalTargetScalarCoefficientAllOrderCoverLp :
    (actualOriginalTargetCore S k →₀ ℝ) →ₗ[ℝ] CoverLp :=
  (actualOriginalCoreCoefficientAllOrderCoverLp S 0 (k-1) hGeom hP j s L hL hLU).comp
    (actualOriginalTargetScalarCoefficientMap S k)

theorem actual_original_target_scalar_all_order_coefficient_cover_norm_le :
    ∃ C : ℝ, ∀ c : actualOriginalTargetCore S k →₀ ℝ,
      ‖actualOriginalTargetScalarCoefficientAllOrderCoverLp S k hGeom hP j s L hL hLU c‖ ≤
        C * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖ := by
  obtain ⟨B,hB,hbound⟩ := actual_original_all_order_coefficient_cover_Lp_norm_le
    S 0 (k-1) hGeom hP j s L hL hLU
  refine ⟨B^(CovariantSobolev.tensorRank 0 j.val) * ‖IY.toContinuousLinearMap‖,?_⟩
  intro c
  change ‖actualOriginalCoreCoefficientAllOrderCoverLp S 0 (k-1) hGeom hP j s L hL hLU
    (actualOriginalTargetScalarCoefficientMap S k c)‖ ≤ _
  calc
    _ ≤ B^(CovariantSobolev.tensorRank 0 j.val) *
        ‖actualOriginalCoreCoefficientJetMap S 0 (k-1)
          (actualOriginalTargetScalarCoefficientMap S k c)‖ := hbound _
    _ ≤ B^(CovariantSobolev.tensorRank 0 j.val) *
        (‖IY.toContinuousLinearMap‖ * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖) :=
      mul_le_mul_of_nonneg_left
        (actual_original_target_scalar_coefficient_jet_norm_le S k TY hTY Y IY c)
        (pow_nonneg (le_trans zero_le_one hB) _)
    _ = _ := (mul_assoc _ _ _).symm

def actualOriginalTargetScalarAllOrderSelectedCoverLinear : Y →L[ℝ] CoverLp :=
  (actualOriginalTargetScalarCoefficientAllOrderCoverLp S k hGeom hP j s L hL hLU).extendOfNorm
    (actualOriginalTargetCoefficientMap S k TY hTY Y IY)

theorem actual_original_target_scalar_all_order_selected_cover_linear_coeff
    (c : actualOriginalTargetCore S k →₀ ℝ) :
    actualOriginalTargetScalarAllOrderSelectedCoverLinear S k TY hTY hGeom hP j s L hL hLU Y IY
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) =
      actualOriginalTargetScalarCoefficientAllOrderCoverLp S k hGeom hP j s L hL hLU c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_target_coefficient_denseRange S k TY hTY Y IY)
    (actual_original_target_scalar_all_order_coefficient_cover_norm_le
      S k TY hTY hGeom hP j s L hL hLU Y IY) c

theorem actual_original_target_scalar_all_order_selected_cover_linear_coeff_value
    (c : actualOriginalTargetCore S k →₀ ℝ) :
    (fun z => actualOriginalTargetScalarAllOrderSelectedCoverLinear S k TY hTY hGeom hP j s L hL hLU Y IY
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[
        Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
          (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z))) L]
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 0 j.val)
        (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j.val s
          (actualOriginalTargetScalarCoefficientMap S k c)).val
        (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j.val s
          (actualOriginalTargetScalarCoefficientMap S k c)).property := by
  rw [actual_original_target_scalar_all_order_selected_cover_linear_coeff]
  exact actual_original_all_order_coefficient_cover_Lp_value S 0 (k-1) hGeom hP j s L hL hLU _

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_ALL_ORDER_SELECTED_COVER_CLM_SAME_CORE_LIFT_END"
#print axioms actualOriginalTargetScalarCoefficientAllOrderCoverLp
#print axioms actual_original_target_scalar_all_order_coefficient_cover_norm_le
#print axioms actualOriginalTargetScalarAllOrderSelectedCoverLinear
#print axioms actual_original_target_scalar_all_order_selected_cover_linear_coeff
#print axioms actual_original_target_scalar_all_order_selected_cover_linear_coeff_value

end ActualOriginalTargetScalarAllOrderCoverLinear










section ActualOriginalTargetTwoFormAllOrderCoverLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : Fin ((k-1)+1)) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (IY : Y ≃L[ℝ] TY)

local notation "CoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 2 j.val) => Model 4)
    ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

def actualOriginalTargetTwoFormCoefficientAllOrderCoverLp :
    (actualOriginalTargetCore S k →₀ ℝ) →ₗ[ℝ] CoverLp :=
  (actualOriginalCoreCoefficientAllOrderCoverLp S 2 (k-1) hGeom hP j s L hL hLU).comp
    (actualOriginalTargetTwoFormCoefficientMap S k)

theorem actual_original_target_two_form_all_order_coefficient_cover_norm_le :
    ∃ C : ℝ, ∀ c : actualOriginalTargetCore S k →₀ ℝ,
      ‖actualOriginalTargetTwoFormCoefficientAllOrderCoverLp S k hGeom hP j s L hL hLU c‖ ≤
        C * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖ := by
  obtain ⟨B,hB,hbound⟩ := actual_original_all_order_coefficient_cover_Lp_norm_le
    S 2 (k-1) hGeom hP j s L hL hLU
  refine ⟨B^(CovariantSobolev.tensorRank 2 j.val) * ‖IY.toContinuousLinearMap‖,?_⟩
  intro c
  change ‖actualOriginalCoreCoefficientAllOrderCoverLp S 2 (k-1) hGeom hP j s L hL hLU
    (actualOriginalTargetTwoFormCoefficientMap S k c)‖ ≤ _
  calc
    _ ≤ B^(CovariantSobolev.tensorRank 2 j.val) *
        ‖actualOriginalCoreCoefficientJetMap S 2 (k-1)
          (actualOriginalTargetTwoFormCoefficientMap S k c)‖ := hbound _
    _ ≤ B^(CovariantSobolev.tensorRank 2 j.val) *
        (‖IY.toContinuousLinearMap‖ * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖) :=
      mul_le_mul_of_nonneg_left
        (actual_original_target_two_form_coefficient_jet_norm_le S k TY hTY Y IY c)
        (pow_nonneg (le_trans zero_le_one hB) _)
    _ = _ := (mul_assoc _ _ _).symm

def actualOriginalTargetTwoFormAllOrderSelectedCoverLinear : Y →L[ℝ] CoverLp :=
  (actualOriginalTargetTwoFormCoefficientAllOrderCoverLp S k hGeom hP j s L hL hLU).extendOfNorm
    (actualOriginalTargetCoefficientMap S k TY hTY Y IY)

theorem actual_original_target_two_form_all_order_selected_cover_linear_coeff
    (c : actualOriginalTargetCore S k →₀ ℝ) :
    actualOriginalTargetTwoFormAllOrderSelectedCoverLinear S k TY hTY hGeom hP j s L hL hLU Y IY
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) =
      actualOriginalTargetTwoFormCoefficientAllOrderCoverLp S k hGeom hP j s L hL hLU c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_target_coefficient_denseRange S k TY hTY Y IY)
    (actual_original_target_two_form_all_order_coefficient_cover_norm_le
      S k TY hTY hGeom hP j s L hL hLU Y IY) c

theorem actual_original_target_two_form_all_order_selected_cover_linear_coeff_value
    (c : actualOriginalTargetCore S k →₀ ℝ) :
    (fun z => actualOriginalTargetTwoFormAllOrderSelectedCoverLinear S k TY hTY hGeom hP j s L hL hLU Y IY
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[
        Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
          (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z))) L]
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 2 j.val)
        (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j.val s
          (actualOriginalTargetTwoFormCoefficientMap S k c)).val
        (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j.val s
          (actualOriginalTargetTwoFormCoefficientMap S k c)).property := by
  rw [actual_original_target_two_form_all_order_selected_cover_linear_coeff]
  exact actual_original_all_order_coefficient_cover_Lp_value S 2 (k-1) hGeom hP j s L hL hLU _

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_TWO_FORM_ALL_ORDER_SELECTED_COVER_CLM_SAME_CORE_LIFT_END"
#print axioms actualOriginalTargetTwoFormCoefficientAllOrderCoverLp
#print axioms actual_original_target_two_form_all_order_coefficient_cover_norm_le
#print axioms actualOriginalTargetTwoFormAllOrderSelectedCoverLinear
#print axioms actual_original_target_two_form_all_order_selected_cover_linear_coeff
#print axioms actual_original_target_two_form_all_order_selected_cover_linear_coeff_value

end ActualOriginalTargetTwoFormAllOrderCoverLinear











section ActualOriginalTargetScalarHigherCoverDerivativeLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (IY : Y ≃L[ℝ] TY)
variable (beta : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) (i : Fin 4)

local notation "InputCore" => actualOriginalTargetCore S k
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

def actualOriginalTargetScalarCoefficientHigherCoverDerivativeLp :
    (InputCore →₀ ℝ) →ₗ[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  (actualOriginalCoreCoefficientHigherCoverDerivativeLp S 0 (k-1) hGeom hP j hj s L hL hLU beta i).comp
    (actualOriginalTargetScalarCoefficientMap S k)

theorem actual_original_target_scalar_higher_coefficient_cover_derivative_norm_le :
    ∃ C : ℝ, ∀ c : InputCore →₀ ℝ,
      ‖actualOriginalTargetScalarCoefficientHigherCoverDerivativeLp S k hGeom hP j hj s L hL hLU beta i c‖ ≤
        C * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖ := by
  obtain ⟨C,hC,hbound⟩ := actual_original_higher_coefficient_cover_derivative_Lp_norm_le
    S 0 (k-1) hGeom hP j hj s L hL hLU beta i
  refine ⟨C * ‖IY.toContinuousLinearMap‖,?_⟩
  intro c
  change ‖actualOriginalCoreCoefficientHigherCoverDerivativeLp S 0 (k-1) hGeom hP j hj s L hL hLU beta i
    (actualOriginalTargetScalarCoefficientMap S k c)‖ ≤ _
  calc
    _ ≤ C * ‖actualOriginalCoreCoefficientJetMap S 0 (k-1)
        (actualOriginalTargetScalarCoefficientMap S k c)‖ := hbound _
    _ ≤ C * (‖IY.toContinuousLinearMap‖ * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖) :=
      mul_le_mul_of_nonneg_left
        (actual_original_target_scalar_coefficient_jet_norm_le S k TY hTY Y IY c) hC
    _ = _ := (mul_assoc _ _ _).symm


def actualOriginalTargetScalarHigherCoverDerivativeLinear : Y →L[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  (actualOriginalTargetScalarCoefficientHigherCoverDerivativeLp S k hGeom hP j hj s L hL hLU beta i).extendOfNorm
    (actualOriginalTargetCoefficientMap S k TY hTY Y IY)

theorem actual_original_target_scalar_higher_cover_derivative_linear_coeff (c : InputCore →₀ ℝ) :
    actualOriginalTargetScalarHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) =
      actualOriginalTargetScalarCoefficientHigherCoverDerivativeLp S k hGeom hP j hj s L hL hLU beta i c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_target_coefficient_denseRange S k TY hTY Y IY)
    (actual_original_target_scalar_higher_coefficient_cover_derivative_norm_le
      S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i) c

theorem actual_original_target_scalar_higher_cover_derivative_linear_coeff_value (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalTargetScalarHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[CoverMeasure]
      fun z => fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank 0 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).val
        (actualOriginalCoreCoefficientHigherChartTensor S 0 (k-1) hGeom hP j s (actualOriginalTargetScalarCoefficientMap S k c)).property w
        (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  rw [actual_original_target_scalar_higher_cover_derivative_linear_coeff]
  exact actual_original_higher_coefficient_cover_derivative_Lp_value S 0 (k-1) hGeom hP j hj s L hL hLU beta i _

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_SCALAR_HIGHER_COORDINATE_COVER_DERIVATIVE_CLM_DENSE_SAME_VALUES_END"
#print axioms actualOriginalTargetScalarCoefficientHigherCoverDerivativeLp
#print axioms actual_original_target_scalar_higher_coefficient_cover_derivative_norm_le
#print axioms actualOriginalTargetScalarHigherCoverDerivativeLinear
#print axioms actual_original_target_scalar_higher_cover_derivative_linear_coeff
#print axioms actual_original_target_scalar_higher_cover_derivative_linear_coeff_value

end ActualOriginalTargetScalarHigherCoverDerivativeLinear









section ActualOriginalTargetTwoFormHigherCoverDerivativeLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k-1) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (IY : Y ≃L[ℝ] TY)
variable (beta : Fin (CovariantSobolev.tensorRank 2 j) → Fin 4) (i : Fin 4)

local notation "InputCore" => actualOriginalTargetCore S k
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

def actualOriginalTargetTwoFormCoefficientHigherCoverDerivativeLp :
    (InputCore →₀ ℝ) →ₗ[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  (actualOriginalCoreCoefficientHigherCoverDerivativeLp S 2 (k-1) hGeom hP j hj s L hL hLU beta i).comp
    (actualOriginalTargetTwoFormCoefficientMap S k)

theorem actual_original_target_two_form_higher_coefficient_cover_derivative_norm_le :
    ∃ C : ℝ, ∀ c : InputCore →₀ ℝ,
      ‖actualOriginalTargetTwoFormCoefficientHigherCoverDerivativeLp S k hGeom hP j hj s L hL hLU beta i c‖ ≤
        C * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖ := by
  obtain ⟨C,hC,hbound⟩ := actual_original_higher_coefficient_cover_derivative_Lp_norm_le
    S 2 (k-1) hGeom hP j hj s L hL hLU beta i
  refine ⟨C * ‖IY.toContinuousLinearMap‖,?_⟩
  intro c
  change ‖actualOriginalCoreCoefficientHigherCoverDerivativeLp S 2 (k-1) hGeom hP j hj s L hL hLU beta i
    (actualOriginalTargetTwoFormCoefficientMap S k c)‖ ≤ _
  calc
    _ ≤ C * ‖actualOriginalCoreCoefficientJetMap S 2 (k-1)
        (actualOriginalTargetTwoFormCoefficientMap S k c)‖ := hbound _
    _ ≤ C * (‖IY.toContinuousLinearMap‖ * ‖actualOriginalTargetCoefficientMap S k TY hTY Y IY c‖) :=
      mul_le_mul_of_nonneg_left
        (actual_original_target_two_form_coefficient_jet_norm_le S k TY hTY Y IY c) hC
    _ = _ := (mul_assoc _ _ _).symm


def actualOriginalTargetTwoFormHigherCoverDerivativeLinear : Y →L[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  (actualOriginalTargetTwoFormCoefficientHigherCoverDerivativeLp S k hGeom hP j hj s L hL hLU beta i).extendOfNorm
    (actualOriginalTargetCoefficientMap S k TY hTY Y IY)

theorem actual_original_target_two_form_higher_cover_derivative_linear_coeff (c : InputCore →₀ ℝ) :
    actualOriginalTargetTwoFormHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) =
      actualOriginalTargetTwoFormCoefficientHigherCoverDerivativeLp S k hGeom hP j hj s L hL hLU beta i c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_target_coefficient_denseRange S k TY hTY Y IY)
    (actual_original_target_two_form_higher_coefficient_cover_derivative_norm_le
      S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i) c

theorem actual_original_target_two_form_higher_cover_derivative_linear_coeff_value (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalTargetTwoFormHigherCoverDerivativeLinear S k TY hTY hGeom hP j hj s L hL hLU Y IY beta i
      (actualOriginalTargetCoefficientMap S k TY hTY Y IY c) z) =ᵐ[CoverMeasure]
      fun z => fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank 2 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).val
        (actualOriginalCoreCoefficientHigherChartTensor S 2 (k-1) hGeom hP j s (actualOriginalTargetTwoFormCoefficientMap S k c)).property w
        (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  rw [actual_original_target_two_form_higher_cover_derivative_linear_coeff]
  exact actual_original_higher_coefficient_cover_derivative_Lp_value S 2 (k-1) hGeom hP j hj s L hL hLU beta i _

run_cmd recordBoundary "ACTUAL_ORIGINAL_TARGET_TWO_FORM_HIGHER_COORDINATE_COVER_DERIVATIVE_CLM_DENSE_SAME_VALUES_END"
#print axioms actualOriginalTargetTwoFormCoefficientHigherCoverDerivativeLp
#print axioms actual_original_target_two_form_higher_coefficient_cover_derivative_norm_le
#print axioms actualOriginalTargetTwoFormHigherCoverDerivativeLinear
#print axioms actual_original_target_two_form_higher_cover_derivative_linear_coeff
#print axioms actual_original_target_two_form_higher_cover_derivative_linear_coeff_value

end ActualOriginalTargetTwoFormHigherCoverDerivativeLinear










end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
