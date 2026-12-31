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











section ActualOriginalNativeHigherJetLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def actualOriginalNativeSmoothFirstJetLift (p : ℕ) :
    actualOriginalNativeSmoothTensors S p →ₗ[ℝ] actualOriginalNativeSmoothTensors S (p+1) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  exact (actualOriginalNativeSmoothFirstJet S p).codRestrict (actualOriginalNativeSmoothTensors S (p+1))
    (fun T => AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T.val T.property 1)

def actualOriginalNativeSmoothJetLinear (p : ℕ) : (j : ℕ) →
    actualOriginalNativeSmoothTensors S p →ₗ[ℝ]
      actualOriginalNativeSmoothTensors S (CovariantSobolev.tensorRank p j)
  | 0 => LinearMap.id
  | j+1 => (actualOriginalNativeSmoothFirstJetLift S (CovariantSobolev.tensorRank p j)).comp
      (actualOriginalNativeSmoothJetLinear p j)

theorem actual_original_native_smooth_jet_linear_value (p j : ℕ)
    (T : actualOriginalNativeSmoothTensors S p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    (actualOriginalNativeSmoothJetLinear S p j T).val =
      AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T.val T.property j := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  induction j with
  | zero => rfl
  | succ j ih =>
      have hTj : actualOriginalNativeSmoothJetLinear S p j T =
          (⟨AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T.val T.property j,
            AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T.val T.property j⟩ :
            actualOriginalNativeSmoothTensors S (CovariantSobolev.tensorRank p j)) := Subtype.ext ih
      change actualOriginalNativeSmoothFirstJet S (CovariantSobolev.tensorRank p j)
        (actualOriginalNativeSmoothJetLinear S p j T) = _
      rw [hTj]
      rfl

theorem actual_original_native_higher_jet_linear_readout (p j : ℕ)
    (T : actualOriginalNativeSmoothTensors S p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ q : ASDGeometry.Complement S.completion,
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T.val j q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis ((actualOriginalNativeSmoothJetLinear S p j T).val q) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro q
  rw [actual_original_native_smooth_jet_linear_value]
  simpa only [one_smul] using! LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
    (fun _ => 1) T.val j q
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T.val T.property j q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T.val T.property j q).symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_ALL_ORDERS_SMOOTH_COVARIANT_JET_LINEAR_MAPS_AND_LITERAL_OLD_JET_READOUT_END"
#print axioms actualOriginalNativeSmoothFirstJetLift
#print axioms actualOriginalNativeSmoothJetLinear
#print axioms actual_original_native_smooth_jet_linear_value
#print axioms actual_original_native_higher_jet_linear_readout

end ActualOriginalNativeHigherJetLinear






section ActualOriginalHigherCoefficientJetControl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (s : Completion.Surface d)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

theorem actual_original_core_coefficient_chart_higher_jet (j : ℕ) (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoreCoefficientChartTensor S s p k c).val j =
    Finsupp.linearCombination ℝ (fun a : OriginalCore =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) c := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let T (a : OriginalCore) : actualOriginalNativeSmoothTensors S p := ⟨a.val.val,a.val.property.1⟩
  have hJ : (actualOriginalNativeSmoothJetLinear S p j (actualOriginalCoreCoefficientNativeSmoothTensor S p k c)).val =
      Finsupp.linearCombination ℝ (fun a : OriginalCore => (actualOriginalNativeSmoothJetLinear S p j (T a)).val) c := by
    simp only [actualOriginalCoreCoefficientNativeSmoothTensor,Finsupp.linearCombination_apply,
      Finsupp.sum,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,T]
  rw [← actual_original_core_coefficient_native_smooth_tensor_value S p k s c]
  funext q
  have h := congrArg (fun W : ASDAdjoint.CovariantTensor S.bundle (CovariantSobolev.tensorRank p j) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (W q)) hJ
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    map_sum,map_smul,← actual_original_native_higher_jet_linear_readout,T] using h

theorem actual_original_core_coefficient_chart_higher_jet_ae (j : Fin (k+1)) (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (fun q => actualOriginalCoreCoefficientJetMap S p k c j q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoreCoefficientChartTensor S s p k c).val j.val := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  apply (actual_original_core_coefficient_jet_component_ae S p k c j).trans
  exact Eventually.of_forall fun q =>
    (congrFun (actual_original_core_coefficient_chart_higher_jet S p k s j.val c) q).symm

theorem actual_original_core_coefficient_chart_higher_jet_L2_control
    (j : Fin (k+1)) (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let W := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoreCoefficientChartTensor S s p k c).val j.val
    MemLp W 2 S.measure ∧ (eLpNorm W 2 S.measure).toReal ≤ ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let W := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoreCoefficientChartTensor S s p k c).val j.val
  have hv := actual_original_core_coefficient_chart_higher_jet_ae S p k s j c
  refine ⟨(memLp_congr_ae hv).mp (Lp.memLp (actualOriginalCoreCoefficientJetMap S p k c j)),?_⟩
  have hn : ‖actualOriginalCoreCoefficientJetMap S p k c j‖ = (eLpNorm W 2 S.measure).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hv]
  rw [← hn]
  exact PiLp.norm_apply_le (actualOriginalCoreCoefficientJetMap S p k c) j

run_cmd recordBoundary "ACTUAL_ORIGINAL_FINITE_COEFFICIENT_ALL_LITERAL_NATIVE_JETS_AE_L2_AND_FULL_SOURCE_JET_NORM_CONTROL_END"
#print axioms actual_original_core_coefficient_chart_higher_jet
#print axioms actual_original_core_coefficient_chart_higher_jet_ae
#print axioms actual_original_core_coefficient_chart_higher_jet_L2_control

end ActualOriginalHigherCoefficientJetControl






section ActualNativeJetAllOrbifoldCharts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_orbifold_smooth_of_smooth_raw_cover_extension
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G n C.chart))
    (hraw : ∀ z : ASDAdjoint.OffAxisSource (G := G) n C.chart,
      f z.val = actualOriginalNativeTensorRawCoverRead E C p T z.val) :
    ASDAdjoint.OrbifoldSmoothTensorInChart E C p T := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedSpace
  refine ⟨f,hf,?_,?_⟩
  · intro z v
    rw [hraw z]
    exact actual_original_native_tensor_raw_cover_read_apply E C p T z v
  · intro k z hz v
    let R := actualNormalDeckRotation (ASDAdjoint.deckCircle n k)
    let U := ASDGeometry.uniformizingSource G n C.chart
    let rv : Fin p → Model 4 := fun j => R (v j)
    have hRm : Set.MapsTo R U U := fun y hy => by
      change actualNormalDeckRotation (ASDAdjoint.deckCircle n k) y ∈ U
      rw [actual_normal_deck_rotation_original]
      exact C.deck_source k y hy
    have hleft : ContinuousOn (fun y => f (R y) rv) U :=
      (actualFixedTensorEvaluation p rv).continuous.comp_continuousOn
        (hf.continuousOn.comp R.continuous.continuousOn hRm)
    have hright : ContinuousOn (fun y => C.isotropy k (f y v)) U :=
      (C.isotropy k).continuous.comp_continuousOn
        ((actualFixedTensorEvaluation p v).continuous.comp_continuousOn hf.continuousOn)
    have heq : Set.EqOn (fun y => f (R y) rv) (fun y => C.isotropy k (f y v))
        (ASDAdjoint.OffAxisSource (G := G) n C.chart) := by
      intro y hy
      let Y : ASDAdjoint.OffAxisSource (G := G) n C.chart := ⟨y,hy⟩
      let Z : ASDAdjoint.OffAxisSource (G := G) n C.chart :=
        ⟨ASDAdjoint.deckCoordinates n k y,actual_original_deck_preserves_off_axis_source E C k y hy⟩
      have hRy : R y = Z.val := actual_normal_deck_rotation_original n k y
      change f (R y) rv = C.isotropy k (f y v)
      rw [hRy,hraw Z,hraw Y]
      have hd := actual_original_native_tensor_raw_cover_read_deck E C p T k y v
      rw [(actual_original_deck_coordinates_hasFDerivAt n k y).fderiv] at hd
      exact hd
    have hall := heq.of_subset_closure hleft hright (fun _ hy => hy.1)
      (actual_full_source_subset_closure_off_axis n C.chart)
    rw [(actual_original_deck_coordinates_hasFDerivAt n k z).fderiv]
    change f (ASDAdjoint.deckCoordinates n k z) rv = C.isotropy k (f z v)
    rw [← actual_normal_deck_rotation_original n k z]
    exact hall hz

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
variable (hP : Nonempty (ASDGeometry.Complement S.completion))

include hGeom hP in
theorem actual_original_native_first_jet_all_orbifold_charts
    (p : ℕ) (T : actualOriginalNativeSmoothTensors S p)
    (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T.val) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas (p+1)
      (actualOriginalNativeSmoothFirstJetLift S p T).val := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro s
  obtain ⟨B,hB,hread⟩ := actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T.val (hT s)
  apply actual_original_orbifold_smooth_of_smooth_raw_cover_extension S.bundle (S.atlas.charts s) (p+1)
    (actualOriginalNativeSmoothFirstJetLift S p T).val
    (actualOriginalCoverFirstJetTensor S hGeom s p B theta)
    (actual_original_cover_first_jet_tensor_contDiffOn S hGeom s p B hB.1 theta
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T.val (hT s)))
  intro z
  exact (hread p T.val T.property (hT s) z).symm

include hGeom hP in
theorem actual_original_native_higher_jet_all_orbifold_charts
    (p j : ℕ) (T : actualOriginalNativeSmoothTensors S p)
    (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T.val) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas (CovariantSobolev.tensorRank p j)
      (actualOriginalNativeSmoothJetLinear S p j T).val := by
  induction j with
  | zero => exact hT
  | succ j ih =>
      exact actual_original_native_first_jet_all_orbifold_charts S hGeom hP
        (CovariantSobolev.tensorRank p j) (actualOriginalNativeSmoothJetLinear S p j T) ih

run_cmd recordBoundary "ACTUAL_ORIGINAL_ALL_NATIVE_COVARIANT_JETS_RETAIN_ALL_ORIGINAL_FULL_AXIS_ORBIFOLD_CHARTS_AND_DECK_VALUES_END"
#print axioms actual_original_orbifold_smooth_of_smooth_raw_cover_extension
#print axioms actual_original_native_first_jet_all_orbifold_charts
#print axioms actual_original_native_higher_jet_all_orbifold_charts

end ActualNativeJetAllOrbifoldCharts






section ActualNativeHigherJetZeroFirstReadout

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem actual_original_native_higher_jet_zero_readout (p j : ℕ)
    (T : actualOriginalNativeSmoothTensors S p) (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalNativeSmoothJetLinear S p j T).val 0 q =
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T.val j q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  rw [actual_original_native_zero_jet_readout]
  exact (actual_original_native_higher_jet_linear_readout S p j T q).symm

theorem actual_original_native_higher_jet_first_readout (p j : ℕ)
    (T : actualOriginalNativeSmoothTensors S p) (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalNativeSmoothJetLinear S p j T).val 1 q =
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T.val (j+1) q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  rw [actual_original_native_first_jet_linear_readout]
  exact (actual_original_native_higher_jet_linear_readout S p (j+1) T q).symm

variable (p k : ℕ) (s : Completion.Surface d)
local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

include s in
theorem actual_original_native_higher_coefficient_zero_first_L2_control
    (j : ℕ) (hj : j+1 ≤ k) (c : OriginalCore →₀ ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let T := actualOriginalCoreCoefficientNativeSmoothTensor S p k c
    let W := (actualOriginalNativeSmoothJetLinear S p j T).val
    let V0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) W 0
    let V1 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) W 1
    MemLp V0 2 S.measure ∧ MemLp V1 2 S.measure ∧
      (eLpNorm V0 2 S.measure).toReal ≤ ‖actualOriginalCoreCoefficientJetMap S p k c‖ ∧
      (eLpNorm V1 2 S.measure).toReal ≤ ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let T := actualOriginalCoreCoefficientNativeSmoothTensor S p k c
  let W := (actualOriginalNativeSmoothJetLinear S p j T).val
  have h0 : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) W 0 =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoreCoefficientChartTensor S s p k c).val j := by
    funext q
    rw [actual_original_native_higher_jet_zero_readout,
      actual_original_core_coefficient_native_smooth_tensor_value S p k s c]
  have h1 : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) W 1 =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoreCoefficientChartTensor S s p k c).val (j+1) := by
    funext q
    rw [actual_original_native_higher_jet_first_readout,
      actual_original_core_coefficient_native_smooth_tensor_value S p k s c]
  dsimp only
  rw [h0,h1]
  obtain ⟨hm0,hn0⟩ := actual_original_core_coefficient_chart_higher_jet_L2_control S p k s
    ⟨j,Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ c
  obtain ⟨hm1,hn1⟩ := actual_original_core_coefficient_chart_higher_jet_L2_control S p k s
    ⟨j+1,Nat.lt_succ_of_le hj⟩ c
  exact ⟨hm0,hm1,hn0,hn1⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_NATIVE_JET_ZERO_AND_FIRST_READS_ARE_SAME_ORIGINAL_CONSECUTIVE_JETS_WITH_L2_SOURCE_CONTROL_END"
#print axioms actual_original_native_higher_jet_zero_readout
#print axioms actual_original_native_higher_jet_first_readout
#print axioms actual_original_native_higher_coefficient_zero_first_L2_control

end ActualNativeHigherJetZeroFirstReadout





section ActualOriginalHigherCoefficientChartTensor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ)
local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k

theorem actual_original_core_coefficient_native_all_orbifold_charts (c : OriginalCore →₀ ℝ) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p
      (actualOriginalCoreCoefficientNativeSmoothTensor S p k c).val := by
  intro s
  rw [actual_original_core_coefficient_native_smooth_tensor_value S p k s c]
  exact (actualOriginalCoreCoefficientChartTensor S s p k c).property

variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))

include hGeom hP in
def actualOriginalCoreCoefficientHigherChartTensor (j : ℕ) (s : Completion.Surface d) :
    (OriginalCore →₀ ℝ) →ₗ[ℝ]
      originalChartSmoothTensors S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank p j) :=
  (((actualOriginalNativeSmoothTensors S (CovariantSobolev.tensorRank p j)).subtype).comp
    ((actualOriginalNativeSmoothJetLinear S p j).comp
      (actualOriginalCoreCoefficientNativeSmoothTensor S p k))).codRestrict
        (originalChartSmoothTensors S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank p j))
        (fun c => (actual_original_native_higher_jet_all_orbifold_charts S hGeom hP p j
          (actualOriginalCoreCoefficientNativeSmoothTensor S p k c)
          (actual_original_core_coefficient_native_all_orbifold_charts S p k c)) s)

theorem actual_original_core_coefficient_higher_chart_tensor_value
    (j : ℕ) (s : Completion.Surface d) (c : OriginalCore →₀ ℝ) :
    (actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c).val =
      (actualOriginalNativeSmoothJetLinear S p j
        (actualOriginalCoreCoefficientNativeSmoothTensor S p k c)).val := rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_COEFFICIENT_HIGHER_JET_SAME_NATIVE_TENSOR_LINEARLY_IN_EVERY_ORIGINAL_CHART_END"
#print axioms actual_original_core_coefficient_native_all_orbifold_charts
#print axioms actualOriginalCoreCoefficientHigherChartTensor
#print axioms actual_original_core_coefficient_higher_chart_tensor_value

end ActualOriginalHigherCoefficientChartTensor



section ActualHigherChartCoverL2Control

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_chart_cover_memLp_of_native_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T 0) 2 S.measure →
    MemLp (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) 2
      (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z))) L) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedSpace
  intro h0
  obtain ⟨B,_hB,hbound⟩ := actual_original_chart_tensor_selected_cover_L2_norm_bound S hGeom s hP L hL hLU
  exact (hbound p T hT h0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0.eLpNorm_lt_top)

theorem actual_original_higher_coefficient_chart_cover_L2_control
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (j : ℕ) (hj : j+1 ≤ k)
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
      let Hc := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c
      let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank p j) Hc.val Hc.property
      MemLp theta 2 mu ∧ (eLpNorm theta 2 mu).toReal ≤
        B^(CovariantSobolev.tensorRank p j) * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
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
  let Hc := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c
  have hc := actual_original_native_higher_coefficient_zero_first_L2_control S p k s j hj c
  have h0 : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 0) 2 S.measure := hc.1
  have hn : (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 0) 2 S.measure).toReal ≤
      ‖actualOriginalCoreCoefficientJetMap S p k c‖ := hc.2.2.1
  have hm := actual_original_chart_cover_memLp_of_native_zero S hGeom s hP L hL hLU
    (CovariantSobolev.tensorRank p j) Hc.val Hc.property h0
  have hb := hbound (CovariantSobolev.tensorRank p j) Hc.val Hc.property h0
  have ht := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0.eLpNorm_lt_top).ne hb
  have hBp : 0 ≤ B^(CovariantSobolev.tensorRank p j) := pow_nonneg (le_trans zero_le_one hB) _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hBp] at ht
  exact ⟨hm,ht.trans (mul_le_mul_of_nonneg_left hn hBp)⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_NATIVE_COEFFICIENT_CHART_L2_MEMBERSHIP_AND_ORIGINAL_FULL_SOURCE_JET_NORM_CONTROL_END"
#print axioms actual_original_chart_cover_memLp_of_native_zero
#print axioms actual_original_higher_coefficient_chart_cover_L2_control

end ActualHigherChartCoverL2Control



section ActualHigherCoefficientCoverLpLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (hGeom : S.GeometryConditions)
variable (hP : Nonempty (ASDGeometry.Complement S.completion)) (j : ℕ) (hj : j+1 ≤ k)
variable (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "HigherFiber" => ContinuousMultilinearMap ℝ
  (fun _ : Fin (CovariantSobolev.tensorRank p j) => Model 4) ASDAdjoint.AdjointModel
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L
local notation "HigherChart" c:max => actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c
local notation "HigherLift" c:max => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
  (CovariantSobolev.tensorRank p j) (Subtype.val (HigherChart c)) (Subtype.property (HigherChart c))

include hj hL hLU in
theorem actual_original_higher_coefficient_cover_memLp (c : OriginalCore →₀ ℝ) :
    MemLp (HigherLift c) 2 CoverMeasure := by
  obtain ⟨B,hB,hbound⟩ := actual_original_higher_coefficient_chart_cover_L2_control
    S p k hGeom hP j hj s L hL hLU
  exact (hbound c).1

def actualOriginalCoreCoefficientHigherCoverLp : (OriginalCore →₀ ℝ) →ₗ[ℝ] Lp HigherFiber 2 CoverMeasure := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  let hm := actual_original_higher_coefficient_cover_memLp S p k hGeom hP j hj s L hL hLU
  let f (c : OriginalCore →₀ ℝ) : Lp HigherFiber 2 CoverMeasure := (hm c).toLp (HigherLift c)
  have hv (c : OriginalCore →₀ ℝ) : (fun z => f c z) =ᵐ[CoverMeasure] HigherLift c :=
    (hm c).coeFn_toLp
  let Q := (originalFullCoverTensorRead S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank p j)).comp
      (actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s)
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

theorem actual_original_higher_coefficient_cover_Lp_value (c : OriginalCore →₀ ℝ) :
    (fun z => actualOriginalCoreCoefficientHigherCoverLp S p k hGeom hP j hj s L hL hLU c z)
      =ᵐ[CoverMeasure] HigherLift c := by
  exact (actual_original_higher_coefficient_cover_memLp S p k hGeom hP j hj s L hL hLU c).coeFn_toLp

theorem actual_original_higher_coefficient_cover_Lp_norm_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c : OriginalCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientHigherCoverLp S p k hGeom hP j hj s L hL hLU c‖ ≤
        B^(CovariantSobolev.tensorRank p j) * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  obtain ⟨B,hB,hbound⟩ := actual_original_higher_coefficient_chart_cover_L2_control
    S p k hGeom hP j hj s L hL hLU
  refine ⟨B,hB,?_⟩
  intro c
  rw [Lp.norm_def,eLpNorm_congr_ae
    (actual_original_higher_coefficient_cover_Lp_value S p k hGeom hP j hj s L hL hLU c)]
  exact (hbound c).2

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_COEFFICIENT_COVER_LP_LINEAR_SAME_LIFT_AND_FULL_SOURCE_JET_BOUND_END"
#print axioms actual_original_higher_coefficient_cover_memLp
#print axioms actualOriginalCoreCoefficientHigherCoverLp
#print axioms actual_original_higher_coefficient_cover_Lp_value
#print axioms actual_original_higher_coefficient_cover_Lp_norm_le

end ActualHigherCoefficientCoverLpLinear



section ActualOriginalSourceHigherCoverLinear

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
variable (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)

local notation "InputCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint k
local notation "CoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j) => Model 4)
    ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

theorem actual_original_source_higher_coefficient_cover_norm_le :
    ∃ C : ℝ, ∀ c : InputCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientHigherCoverLp S 1 k hGeom hP j hj s L hL hLU c‖ ≤
        C * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖ := by
  obtain ⟨B,hB,hbound⟩ := actual_original_higher_coefficient_cover_Lp_norm_le
    S 1 k hGeom hP j hj s L hL hLU
  refine ⟨B^(CovariantSobolev.tensorRank 1 j) * ‖IX.toContinuousLinearMap‖,?_⟩
  intro c
  have hjv : ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ =
      ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by
    rw [← actual_original_source_coefficient_jet_value S k SX hSX X IX c]
    rfl
  calc
    _ ≤ B^(CovariantSobolev.tensorRank 1 j) * ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ := hbound c
    _ = B^(CovariantSobolev.tensorRank 1 j) *
        ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by rw [hjv]
    _ ≤ B^(CovariantSobolev.tensorRank 1 j) *
        (‖IX.toContinuousLinearMap‖ * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖) :=
      mul_le_mul_of_nonneg_left (IX.toContinuousLinearMap.le_opNorm _)
        (pow_nonneg (le_trans zero_le_one hB) _)
    _ = _ := (mul_assoc _ _ _).symm

def actualOriginalSourceHigherSelectedCoverLinear : X →L[ℝ] CoverLp :=
  (actualOriginalCoreCoefficientHigherCoverLp S 1 k hGeom hP j hj s L hL hLU).extendOfNorm
    (actualOriginalSourceCoefficientMap S k SX hSX X IX)

theorem actual_original_source_higher_selected_cover_linear_coeff (c : InputCore →₀ ℝ) :
    actualOriginalSourceHigherSelectedCoverLinear S k SX hSX hGeom hP j hj s L hL hLU X IX
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) =
      actualOriginalCoreCoefficientHigherCoverLp S 1 k hGeom hP j hj s L hL hLU c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_source_coefficient_denseRange S k SX hSX X IX)
    (actual_original_source_higher_coefficient_cover_norm_le
      S k SX hSX hGeom hP j hj s L hL hLU X IX) c

theorem actual_original_source_higher_selected_cover_linear_coeff_value (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalSourceHigherSelectedCoverLinear S k SX hSX hGeom hP j hj s L hL hLU X IX
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[
        Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
          (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z))) L]
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property := by
  rw [actual_original_source_higher_selected_cover_linear_coeff]
  exact actual_original_higher_coefficient_cover_Lp_value S 1 k hGeom hP j hj s L hL hLU c

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_HIGHER_SELECTED_COVER_CLM_DENSE_COEFFICIENT_SAME_LIFT_END"
#print axioms actual_original_source_higher_coefficient_cover_norm_le
#print axioms actualOriginalSourceHigherSelectedCoverLinear
#print axioms actual_original_source_higher_selected_cover_linear_coeff
#print axioms actual_original_source_higher_selected_cover_linear_coeff_value

end ActualOriginalSourceHigherCoverLinear


section ActualHigherCoefficientCoverDerivativeL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_higher_coefficient_chart_cover_derivative_L2_control
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (j : ℕ) (hj : j+1 ≤ k)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    let mu := Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z))) L
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k →₀ ℝ,
      let Hc := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c
      let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank p j) Hc.val Hc.property
      ∀ (beta : Fin (CovariantSobolev.tensorRank p j) → Fin 4) (i : Fin 4),
        let df := fun z => fderiv ℝ (fun w => theta w
          (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)
        MemLp df 2 mu ∧ (eLpNorm df 2 mu).toReal ≤ C * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  obtain ⟨M,B,hM,hB,hbound⟩ := actual_original_chart_tensor_selected_cover_derivative_global_norm_bound
    S hGeom s hP (CovariantSobolev.tensorRank p j) L hL hLU
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hBp : 0 ≤ B^(CovariantSobolev.tensorRank p j) := pow_nonneg (le_trans zero_le_one hB) _
  refine ⟨M * (1+B^(CovariantSobolev.tensorRank p j)),mul_nonneg hM0 (by positivity),?_⟩
  intro c
  let Hc := actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c
  let Nc := actualOriginalNativeSmoothJetLinear S p j (actualOriginalCoreCoefficientNativeSmoothTensor S p k c)
  have hTs : actualOriginalNativeSmoothPredicate S (CovariantSobolev.tensorRank p j) Hc.val := Nc.property
  have hc := actual_original_native_higher_coefficient_zero_first_L2_control S p k s j hj c
  have h0 : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 0) 2 S.measure := hc.1
  have h1 : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 1) 2 S.measure := hc.2.1
  have hn0 : (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 0) 2 S.measure).toReal ≤
      ‖actualOriginalCoreCoefficientJetMap S p k c‖ := hc.2.2.1
  have hn1 : (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Hc.val 1) 2 S.measure).toReal ≤
      ‖actualOriginalCoreCoefficientJetMap S p k c‖ := hc.2.2.2
  intro beta i
  have hb := hbound Hc.val hTs Hc.property h0 h1 beta i
  have ht : ENNReal.ofReal M *
      (eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) Hc.val 1) 2 S.measure +
        ENNReal.ofReal (B^(CovariantSobolev.tensorRank p j)) *
        eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) Hc.val 0) 2 S.measure) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨h1.eLpNorm_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0.eLpNorm_lt_top⟩)
  have hm : MemLp _ 2 _ := hb.trans_lt ht
  have hr := ENNReal.toReal_mono ht.ne hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM0,
    ENNReal.toReal_add h1.eLpNorm_lt_top.ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0.eLpNorm_lt_top).ne,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hBp] at hr
  refine ⟨hm,hr.trans ?_⟩
  calc
    _ ≤ M * (‖actualOriginalCoreCoefficientJetMap S p k c‖ +
        B^(CovariantSobolev.tensorRank p j) * ‖actualOriginalCoreCoefficientJetMap S p k c‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hn1 (mul_le_mul_of_nonneg_left hn0 hBp)) hM0
    _ = _ := by ring

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_COEFFICIENT_ORDINARY_COVER_DERIVATIVE_L2_AND_WHOLE_JET_BOUND_END"
#print axioms actual_original_higher_coefficient_chart_cover_derivative_L2_control

end ActualHigherCoefficientCoverDerivativeL2



section ActualHigherCoefficientCoordinateDerivativeRead

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (hGeom : S.GeometryConditions)
variable (hP : Nonempty (ASDGeometry.Complement S.completion)) (j : ℕ) (s : Completion.Surface d)
variable (beta : Fin (CovariantSobolev.tensorRank p j) → Fin 4) (i : Fin 4)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "HigherFiber" => ContinuousMultilinearMap ℝ
  (fun _ : Fin (CovariantSobolev.tensorRank p j) => Model 4) ASDAdjoint.AdjointModel
local notation "HigherChart" c:max => actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c

def actualOriginalHigherCoefficientCoordinateDerivativeRead :
    (OriginalCore →₀ ℝ) →ₗ[ℝ]
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart → ASDAdjoint.AdjointModel) where
  toFun c z := originalFullCoverTensorDerivativeRead S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank p j) (HigherChart c) z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
    (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))
  map_add' c d := by
    let Q := (originalFullCoverTensorDerivativeRead S.bundle (S.atlas.charts s)
      (CovariantSobolev.tensorRank p j)).comp
      (actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s)
    funext z
    exact congrArg (fun F => F z (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) (Q.map_add c d)
  map_smul' r c := by
    let Q := (originalFullCoverTensorDerivativeRead S.bundle (S.atlas.charts s)
      (CovariantSobolev.tensorRank p j)).comp
      (actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s)
    funext z
    exact congrArg (fun F => F z (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) (Q.map_smul r c)

theorem actual_original_higher_coefficient_coordinate_derivative_read_at
    (c : OriginalCore →₀ ℝ)
    (z : ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    actualOriginalHigherCoefficientCoordinateDerivativeRead S p k hGeom hP j s beta i c z =
      fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank p j) (HigherChart c).val (HigherChart c).property w
        (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z.val
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank p j) (HigherChart c).val (HigherChart c).property
  have hd : DifferentiableAt ℝ theta z.val :=
    ((original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s)
      (CovariantSobolev.tensorRank p j) (HigherChart c).val (HigherChart c).property).contDiffAt
      ((ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).mem_nhds z.property)).differentiableAt
      (by simp)
  have hh := (actualFixedTensorEvaluation (CovariantSobolev.tensorRank p j)
    (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))).hasFDerivAt.comp z.val hd.hasFDerivAt
  exact (congrArg (fun F => F (EuclideanSpace.basisFun (Fin 4) ℝ i)) hh.fderiv).symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_COEFFICIENT_COORDINATE_DERIVATIVE_LINEAR_READ_SAME_ORDINARY_DERIVATIVE_END"
#print axioms actualOriginalHigherCoefficientCoordinateDerivativeRead
#print axioms actual_original_higher_coefficient_coordinate_derivative_read_at

end ActualHigherCoefficientCoordinateDerivativeRead





section ActualHigherCoefficientCoverDerivativeLpLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) (hGeom : S.GeometryConditions)
variable (hP : Nonempty (ASDGeometry.Complement S.completion)) (j : ℕ) (hj : j+1 ≤ k)
variable (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (beta : Fin (CovariantSobolev.tensorRank p j) → Fin 4) (i : Fin 4)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "HigherChart" c:max => actualOriginalCoreCoefficientHigherChartTensor S p k hGeom hP j s c
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L
local notation "DF" c:max => fun z => fderiv ℝ
  (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank p j) (Subtype.val (HigherChart c)) (Subtype.property (HigherChart c)) w
    (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)

include hj hL hLU in
theorem actual_original_higher_coefficient_cover_derivative_memLp (c : OriginalCore →₀ ℝ) :
    MemLp (DF c) 2 CoverMeasure := by
  obtain ⟨C,hC,hbound⟩ := actual_original_higher_coefficient_chart_cover_derivative_L2_control
    S p k hGeom hP j hj s L hL hLU
  exact (hbound c beta i).1

def actualOriginalCoreCoefficientHigherCoverDerivativeLp :
    (OriginalCore →₀ ℝ) →ₗ[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure := by
  let hm := actual_original_higher_coefficient_cover_derivative_memLp
    S p k hGeom hP j hj s L hL hLU beta i
  let f (c : OriginalCore →₀ ℝ) : Lp ASDAdjoint.AdjointModel 2 CoverMeasure := (hm c).toLp (DF c)
  have hv (c : OriginalCore →₀ ℝ) : (fun z => f c z) =ᵐ[CoverMeasure] DF c := (hm c).coeFn_toLp
  let Q := actualOriginalHigherCoefficientCoordinateDerivativeRead S p k hGeom hP j s beta i
  have hpoint (c : OriginalCore →₀ ℝ) (z) (hz : z ∈ L) :
      Q c ⟨z,hLU hz⟩ = (DF c) z :=
    actual_original_higher_coefficient_coordinate_derivative_read_at
      S p k hGeom hP j s beta i c ⟨z,hLU hz⟩
  refine { toFun := f, map_add' := ?_, map_smul' := ?_ }
  · intro c d
    apply Lp.ext
    filter_upwards [hv (c+d),hv c,hv d,Lp.coeFn_add (f c) (f d),
      ae_restrict_mem hL.isClosed.measurableSet] with z hcd hc hd hadd hz
    rw [hcd,hadd]
    change (DF (c+d)) z = f c z + f d z
    rw [hc,hd]
    calc
      (DF (c+d)) z = Q (c+d) ⟨z,hLU hz⟩ := (hpoint (c+d) z hz).symm
      _ = Q c ⟨z,hLU hz⟩ + Q d ⟨z,hLU hz⟩ :=
        congrArg (fun F => F ⟨z,hLU hz⟩) (Q.map_add c d)
      _ = (DF c) z + (DF d) z := congrArg₂ (fun a b => a+b) (hpoint c z hz) (hpoint d z hz)
  · intro r c
    apply Lp.ext
    filter_upwards [hv (r • c),hv c,Lp.coeFn_smul r (f c),
      ae_restrict_mem hL.isClosed.measurableSet] with z hrc hc hsmul hz
    change f (r • c) z = (r • f c) z
    rw [hrc,hsmul]
    change (DF (r • c)) z = r • f c z
    rw [hc]
    calc
      (DF (r • c)) z = Q (r • c) ⟨z,hLU hz⟩ := (hpoint (r • c) z hz).symm
      _ = r • Q c ⟨z,hLU hz⟩ := congrArg (fun F => F ⟨z,hLU hz⟩) (Q.map_smul r c)
      _ = r • (DF c) z := congrArg (fun a => r • a) (hpoint c z hz)

theorem actual_original_higher_coefficient_cover_derivative_Lp_value (c : OriginalCore →₀ ℝ) :
    (fun z => actualOriginalCoreCoefficientHigherCoverDerivativeLp S p k hGeom hP j hj s L hL hLU beta i c z)
      =ᵐ[CoverMeasure] DF c := by
  exact (actual_original_higher_coefficient_cover_derivative_memLp
    S p k hGeom hP j hj s L hL hLU beta i c).coeFn_toLp

theorem actual_original_higher_coefficient_cover_derivative_Lp_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : OriginalCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientHigherCoverDerivativeLp S p k hGeom hP j hj s L hL hLU beta i c‖ ≤
        C * ‖actualOriginalCoreCoefficientJetMap S p k c‖ := by
  obtain ⟨C,hC,hbound⟩ := actual_original_higher_coefficient_chart_cover_derivative_L2_control
    S p k hGeom hP j hj s L hL hLU
  refine ⟨C,hC,?_⟩
  intro c
  rw [Lp.norm_def,eLpNorm_congr_ae
    (actual_original_higher_coefficient_cover_derivative_Lp_value S p k hGeom hP j hj s L hL hLU beta i c)]
  exact (hbound c beta i).2

run_cmd recordBoundary "ACTUAL_ORIGINAL_HIGHER_COEFFICIENT_ORDINARY_COVER_DERIVATIVE_LP_LINEAR_SAME_DERIVATIVE_END"
#print axioms actual_original_higher_coefficient_cover_derivative_memLp
#print axioms actualOriginalCoreCoefficientHigherCoverDerivativeLp
#print axioms actual_original_higher_coefficient_cover_derivative_Lp_value
#print axioms actual_original_higher_coefficient_cover_derivative_Lp_norm_le

end ActualHigherCoefficientCoverDerivativeLpLinear






section ActualOriginalSourceHigherCoverDerivativeLinear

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
variable (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)
variable (beta : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4) (i : Fin 4)

local notation "InputCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint k
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

theorem actual_original_source_higher_coefficient_cover_derivative_norm_le :
    ∃ C : ℝ, ∀ c : InputCore →₀ ℝ,
      ‖actualOriginalCoreCoefficientHigherCoverDerivativeLp S 1 k hGeom hP j hj s L hL hLU beta i c‖ ≤
        C * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖ := by
  obtain ⟨C,hC,hbound⟩ := actual_original_higher_coefficient_cover_derivative_Lp_norm_le
    S 1 k hGeom hP j hj s L hL hLU beta i
  refine ⟨C * ‖IX.toContinuousLinearMap‖,?_⟩
  intro c
  have hjv : ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ =
      ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by
    rw [← actual_original_source_coefficient_jet_value S k SX hSX X IX c]
    rfl
  calc
    _ ≤ C * ‖actualOriginalCoreCoefficientJetMap S 1 k c‖ := hbound c
    _ = C * ‖IX (actualOriginalSourceCoefficientMap S k SX hSX X IX c)‖ := by rw [hjv]
    _ ≤ C * (‖IX.toContinuousLinearMap‖ * ‖actualOriginalSourceCoefficientMap S k SX hSX X IX c‖) :=
      mul_le_mul_of_nonneg_left (IX.toContinuousLinearMap.le_opNorm _) hC
    _ = _ := (mul_assoc _ _ _).symm

def actualOriginalSourceHigherCoverDerivativeLinear : X →L[ℝ] Lp ASDAdjoint.AdjointModel 2 CoverMeasure :=
  (actualOriginalCoreCoefficientHigherCoverDerivativeLp S 1 k hGeom hP j hj s L hL hLU beta i).extendOfNorm
    (actualOriginalSourceCoefficientMap S k SX hSX X IX)

theorem actual_original_source_higher_cover_derivative_linear_coeff (c : InputCore →₀ ℝ) :
    actualOriginalSourceHigherCoverDerivativeLinear S k SX hSX hGeom hP j hj s L hL hLU X IX beta i
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) =
      actualOriginalCoreCoefficientHigherCoverDerivativeLp S 1 k hGeom hP j hj s L hL hLU beta i c := by
  exact LinearMap.extendOfNorm_eq
    (actual_original_source_coefficient_denseRange S k SX hSX X IX)
    (actual_original_source_higher_coefficient_cover_derivative_norm_le
      S k SX hSX hGeom hP j hj s L hL hLU X IX beta i) c

theorem actual_original_source_higher_cover_derivative_linear_coeff_value (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalSourceHigherCoverDerivativeLinear S k SX hSX hGeom hP j hj s L hL hLU X IX beta i
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[CoverMeasure]
      fun z => fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank 1 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property w
        (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  rw [actual_original_source_higher_cover_derivative_linear_coeff]
  exact actual_original_higher_coefficient_cover_derivative_Lp_value S 1 k hGeom hP j hj s L hL hLU beta i c

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_HIGHER_COORDINATE_COVER_DERIVATIVE_CLM_DENSE_SAME_VALUES_END"
#print axioms actual_original_source_higher_coefficient_cover_derivative_norm_le
#print axioms actualOriginalSourceHigherCoverDerivativeLinear
#print axioms actual_original_source_higher_cover_derivative_linear_coeff
#print axioms actual_original_source_higher_cover_derivative_linear_coeff_value

end ActualOriginalSourceHigherCoverDerivativeLinear







section ActualOriginalSourceHigherMatrixReads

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
variable (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)

local notation "InputCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint k
local notation "HigherFiber" => ContinuousMultilinearMap ℝ
  (fun _ : Fin (CovariantSobolev.tensorRank 1 j) => Model 4) ASDAdjoint.AdjointModel
local notation "CoverMeasure" => Measure.restrict
  (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L

def actualOriginalSourceHigherCoverMatrixRead (beta : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4) :
    X →L[ℝ] Lp FullCoverMatrix 2 CoverMeasure := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  exact (((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).comp
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 1 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))).compLpL 2 CoverMeasure).comp
      (actualOriginalSourceHigherSelectedCoverLinear S k SX hSX hGeom hP j hj s L hL hLU X IX)

theorem actual_original_source_higher_cover_matrix_read_coeff_ae
    (beta : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4) (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalSourceHigherCoverMatrixRead S k SX hSX hGeom hP j hj s L hL hLU X IX beta
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[CoverMeasure]
      fun z => originalAdjointMatrixReadLinear
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property z
          (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) := by
  let _ : NormedAddCommGroup HigherFiber := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ HigherFiber := ContinuousMultilinearMap.normedSpace
  let P := (LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).comp
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 1 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
  apply (P.coeFn_compLpL
    (actualOriginalSourceHigherSelectedCoverLinear S k SX hSX hGeom hP j hj s L hL hLU X IX
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c))).trans
  filter_upwards [actual_original_source_higher_selected_cover_linear_coeff_value
    S k SX hSX hGeom hP j hj s L hL hLU X IX c] with z hz
  rw [hz]
  rfl

def actualOriginalSourceHigherCoverMatrixDerivativeRead
    (beta : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4) (i : Fin 4) :
    X →L[ℝ] Lp FullCoverMatrix 2 CoverMeasure :=
  ((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).compLpL 2 CoverMeasure).comp
    (actualOriginalSourceHigherCoverDerivativeLinear S k SX hSX hGeom hP j hj s L hL hLU X IX beta i)

theorem actual_original_source_higher_cover_matrix_derivative_read_coeff_ae
    (beta : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4) (i : Fin 4) (c : InputCore →₀ ℝ) :
    (fun z => actualOriginalSourceHigherCoverMatrixDerivativeRead S k SX hSX hGeom hP j hj s L hL hLU X IX beta i
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[CoverMeasure]
      fun z => originalAdjointMatrixReadLinear (fderiv ℝ
        (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property w
          (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  apply ((LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear).coeFn_compLpL
    (actualOriginalSourceHigherCoverDerivativeLinear S k SX hSX hGeom hP j hj s L hL hLU X IX beta i
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c))).trans
  filter_upwards [actual_original_source_higher_cover_derivative_linear_coeff_value
    S k SX hSX hGeom hP j hj s L hL hLU X IX beta i c] with z hz
  rw [hz]
  rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_HIGHER_COVER_MATRIX_VALUE_AND_DERIVATIVE_CLM_SAME_COEFFICIENT_VALUES_END"
#print axioms actualOriginalSourceHigherCoverMatrixRead
#print axioms actual_original_source_higher_cover_matrix_read_coeff_ae
#print axioms actualOriginalSourceHigherCoverMatrixDerivativeRead
#print axioms actual_original_source_higher_cover_matrix_derivative_read_coeff_ae

end ActualOriginalSourceHigherMatrixReads






section ActualL2RestrictionZeroExtension

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_L2_restriction_zero_extension
    {A : Type u} [MeasurableSpace A] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure A) (L : Set A) (hL : MeasurableSet L) :
    ∃ Q : Lp F 2 (mu.restrict L) →L[ℝ] Lp F 2 mu,
      ∀ u : Lp F 2 (mu.restrict L), ‖Q u‖ = ‖u‖ ∧
        (fun x => Q u x) =ᵐ[mu] L.indicator (fun x => u x) := by
  classical
  let hm (u : Lp F 2 (mu.restrict L)) : MemLp (L.indicator (fun x => u x)) 2 mu :=
    (memLp_indicator_iff_restrict hL).mpr (Lp.memLp u)
  let f (u : Lp F 2 (mu.restrict L)) : Lp F 2 mu := (hm u).toLp (L.indicator (fun x => u x))
  have hv (u : Lp F 2 (mu.restrict L)) : (fun x => f u x) =ᵐ[mu] L.indicator (fun x => u x) :=
    (hm u).coeFn_toLp
  have ha (u w : Lp F 2 (mu.restrict L)) : f (u+w) = f u + f w := by
    apply Lp.ext
    filter_upwards [hv (u+w),hv u,hv w,Lp.coeFn_add (f u) (f w),
      (ae_restrict_iff' hL).mp (Lp.coeFn_add u w)] with x h1 h2 h3 ho hi
    simp only [Pi.add_apply] at ho hi
    rw [h1,ho,h2,h3]
    by_cases hx : x ∈ L
    · simpa only [Set.indicator_of_mem hx,Pi.add_apply] using hi hx
    · simp only [Set.indicator_of_notMem hx,add_zero]
  have hs (c : ℝ) (u : Lp F 2 (mu.restrict L)) : f (c • u) = c • f u := by
    apply Lp.ext
    filter_upwards [hv (c • u),hv u,Lp.coeFn_smul c (f u),
      (ae_restrict_iff' hL).mp (Lp.coeFn_smul c u)] with x h1 h2 ho hi
    simp only [Pi.smul_apply] at ho hi
    rw [h1,ho,h2]
    by_cases hx : x ∈ L
    · simpa only [Set.indicator_of_mem hx,Pi.smul_apply] using hi hx
    · simp only [Set.indicator_of_notMem hx,smul_zero]
  have hn (u : Lp F 2 (mu.restrict L)) : ‖f u‖ = ‖u‖ := by
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hv u),eLpNorm_indicator_eq_eLpNorm_restrict hL]
  let fl : Lp F 2 (mu.restrict L) →ₗ[ℝ] Lp F 2 mu :=
    {toFun := f,map_add' := ha,map_smul' := hs}
  refine ⟨fl.mkContinuous 1 (fun u => ?_),?_⟩
  · change ‖f u‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact (hn u).le
  · intro u
    exact ⟨hn u,hv u⟩

run_cmd recordBoundary "ACTUAL_L2_RESTRICTED_MEASURE_LINEAR_ISOMETRIC_ZERO_EXTENSION_END"
#print axioms actual_L2_restriction_zero_extension

end ActualL2RestrictionZeroExtension





section FullCoverCompactCutoffProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem full_cover_compact_cutoff_product_smooth
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Model 4)) (hU : IsOpen U)
    (theta : Model 4 → F) (htheta : ContDiffOn ℝ ∞ theta U)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆ U) :
    ContDiff ℝ ∞ (fun z => chi z • theta z) ∧
      HasCompactSupport (fun z => chi z • theta z) ∧
      tsupport (fun z => chi z • theta z) ⊆ tsupport chi ∧
      (∀ z ∈ U, fderiv ℝ (fun w => chi w • theta w) z =
        chi z • fderiv ℝ theta z + (fderiv ℝ chi z).smulRight (theta z)) ∧
      ∀ i : Fin 4,
        Function.support (fun z => fderiv ℝ (fun w => chi w • theta w) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) ⊆ tsupport chi := by
  have hs : tsupport (fun z => chi z • theta z) ⊆ tsupport chi := tsupport_smul_subset_left chi theta
  refine ⟨?_,hchic.of_isClosed_subset (isClosed_tsupport _) hs,hs,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport chi
    · exact hchi.contDiffAt.smul (htheta.contDiffAt (hU.mem_nhds (hchiU hz)))
    · have he : (fun w => chi w • theta w) =ᶠ[𝓝 z] fun _ => (0 : F) := by
        filter_upwards [(isClosed_tsupport chi).isOpen_compl.mem_nhds hz] with w hw
        simp only [image_eq_zero_of_notMem_tsupport hw,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro z hz
    exact fderiv_fun_smul (hchi.differentiable (by simp) z)
      ((htheta.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  · intro i z hz
    by_contra hzc
    have hzp : z ∉ tsupport (fun w => chi w • theta w) := fun h => hzc (hs h)
    have hd := fderiv_of_notMem_tsupport ℝ hzp
    apply hz
    change fderiv ℝ (fun w => chi w • theta w) z (EuclideanSpace.basisFun (Fin 4) ℝ i) = 0
    rw [hd]
    rfl

run_cmd recordBoundary "FULL_COVER_COMPACT_CUTOFF_PRODUCT_GLOBAL_SMOOTH_AND_ACTUAL_DERIVATIVE_END"
#print axioms full_cover_compact_cutoff_product_smooth

end FullCoverCompactCutoffProduct





section ActualCompactScalarL2Multiplier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_L2_compact_continuous_scalar_multiplier
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (c : Model 4 → ℝ) (hc : ContinuousOn c L) :
    ∃ Q : Lp F 2 (mu.restrict L) →L[ℝ] Lp F 2 (mu.restrict L),
      ∀ u : Lp F 2 (mu.restrict L), (fun z => Q u z) =ᵐ[mu.restrict L] fun z => c z • u z := by
  obtain ⟨A,hA⟩ := hL.exists_bound_of_continuousOn hc
  have hAEc : AEStronglyMeasurable c (mu.restrict L) := hc.aestronglyMeasurable hL.isClosed.measurableSet
  have hb (u : Lp F 2 (mu.restrict L)) :
      ∀ᵐ z ∂mu.restrict L, ‖c z • u z‖ ≤ max 0 A * ‖u z‖ := by
    filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hA z hz).trans (le_max_right _ _)) (norm_nonneg _)
  obtain ⟨Q,_hQ,hv⟩ := actual_bounded_pointwise_linear_L2_multiplier (mu.restrict L)
    (fun z (u : F) => c z • u)
    (fun _ _ _ => smul_add _ _ _)
    (fun _ _ _ => smul_comm _ _ _)
    (fun u => hAEc.smul (Lp.aestronglyMeasurable u))
    (max 0 A) (le_max_left _ _)
    hb
  exact ⟨Q,hv⟩

def actualL2CompactScalarMultiplier
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (c : Model 4 → ℝ) (hc : ContinuousOn c L) :
    Lp F 2 (mu.restrict L) →L[ℝ] Lp F 2 (mu.restrict L) :=
  (actual_L2_compact_continuous_scalar_multiplier (F := F) mu L hL c hc).choose

theorem actual_L2_compact_scalar_multiplier_value
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (c : Model 4 → ℝ) (hc : ContinuousOn c L) (u : Lp F 2 (mu.restrict L)) :
    (fun z => actualL2CompactScalarMultiplier mu L hL c hc u z) =ᵐ[mu.restrict L] fun z => c z • u z :=
  (actual_L2_compact_continuous_scalar_multiplier (F := F) mu L hL c hc).choose_spec u

run_cmd recordBoundary "ACTUAL_COMPACT_SCALAR_L2_CONTINUOUS_LINEAR_MULTIPLIER_EXACT_VALUES_END"
#print axioms actual_L2_compact_continuous_scalar_multiplier
#print axioms actualL2CompactScalarMultiplier
#print axioms actual_L2_compact_scalar_multiplier_value

end ActualCompactScalarL2Multiplier





section ActualCompactDensityToBaseL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_measure_restrict_le_density_of_uniform_lower_bound
    {A : Type u} [MeasurableSpace A] (mu : Measure A) (L : Set A) (hL : MeasurableSet L)
    (rho : A → ℝ) (hrho : Measurable rho) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ L, 1 ≤ D * rho x) :
    mu.restrict L ≤ ENNReal.ofReal D • ((mu.withDensity (fun x => ENNReal.ofReal (rho x))).restrict L) := by
  have hAE : (fun _ : A => (1 : ENNReal)) ≤ᵐ[mu.restrict L]
      ENNReal.ofReal D • (fun x => ENNReal.ofReal (rho x)) := by
    filter_upwards [ae_restrict_mem hL] with x hx
    change 1 ≤ ENNReal.ofReal D * ENNReal.ofReal (rho x)
    rw [← ENNReal.ofReal_mul hD]
    exact_mod_cast ENNReal.ofReal_le_ofReal (hbound x hx)
  have h := withDensity_mono hAE
  rw [withDensity_const,one_smul,withDensity_smul _ (hrho.ennreal_ofReal)] at h
  rw [← restrict_withDensity hL] at h
  exact h

theorem actual_compact_positive_density_restrict_domination
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (rho : Model 4 → ℝ) (hrhom : Measurable rho) (hrhoc : ContinuousOn rho L)
    (hrhop : ∀ x ∈ L, 0 < rho x) :
    ∃ D : ℝ, 0 < D ∧ mu.restrict L ≤
      ENNReal.ofReal D • ((mu.withDensity (fun x => ENNReal.ofReal (rho x))).restrict L) := by
  have hc : ContinuousOn (fun x => (rho x)⁻¹) L := hrhoc.inv₀ (fun x hx => (hrhop x hx).ne')
  obtain ⟨A,hA⟩ := hL.exists_bound_of_continuousOn hc
  have hD : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max A 1,hD,actual_measure_restrict_le_density_of_uniform_lower_bound
    mu L hL.isClosed.measurableSet rho hrhom (max A 1) hD.le ?_⟩
  intro x hx
  have hp := hrhop x hx
  have hle : (rho x)⁻¹ ≤ max A 1 := (le_abs_self _).trans ((hA x hx).trans (le_max_left _ _))
  simpa [hp.ne'] using mul_le_mul_of_nonneg_right hle hp.le

theorem actual_compact_density_base_absolutelyContinuous
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (rho : Model 4 → ℝ) (hrhom : Measurable rho) (hrhoc : ContinuousOn rho L)
    (hrhop : ∀ x ∈ L, 0 < rho x) :
    mu.restrict L ≪ ((mu.withDensity (fun x => ENNReal.ofReal (rho x))).restrict L) := by
  obtain ⟨D,_hD,h⟩ := actual_compact_positive_density_restrict_domination mu L hL rho hrhom hrhoc hrhop
  exact Measure.absolutelyContinuous_of_le_smul h

theorem actual_L2_compact_positive_density_to_base
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (rho : Model 4 → ℝ) (hrhom : Measurable rho) (hrhoc : ContinuousOn rho L)
    (hrhop : ∀ x ∈ L, 0 < rho x) :
    ∃ Q : Lp F 2 ((mu.withDensity (fun x => ENNReal.ofReal (rho x))).restrict L) →L[ℝ]
        Lp F 2 (mu.restrict L),
      ∀ u, (fun x => Q u x) =ᵐ[mu.restrict L] fun x => u x := by
  obtain ⟨D,_hD,h⟩ := actual_compact_positive_density_restrict_domination mu L hL rho hrhom hrhoc hrhop
  refine ⟨Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h,?_⟩
  intro u
  exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h u

def actualL2CompactDensityToBase
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (rho : Model 4 → ℝ) (hrhom : Measurable rho) (hrhoc : ContinuousOn rho L)
    (hrhop : ∀ x ∈ L, 0 < rho x) :
    Lp F 2 ((mu.withDensity (fun x => ENNReal.ofReal (rho x))).restrict L) →L[ℝ]
        Lp F 2 (mu.restrict L) :=
  (actual_L2_compact_positive_density_to_base (F := F) mu L hL rho hrhom hrhoc hrhop).choose

theorem actual_L2_compact_density_to_base_value
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (L : Set (Model 4)) (hL : IsCompact L)
    (rho : Model 4 → ℝ) (hrhom : Measurable rho) (hrhoc : ContinuousOn rho L)
    (hrhop : ∀ x ∈ L, 0 < rho x)
    (u : Lp F 2 ((mu.withDensity (fun x => ENNReal.ofReal (rho x))).restrict L)) :
    (fun x => actualL2CompactDensityToBase mu L hL rho hrhom hrhoc hrhop u x) =ᵐ[mu.restrict L] fun x => u x :=
  (actual_L2_compact_positive_density_to_base (F := F) mu L hL rho hrhom hrhoc hrhop).choose_spec u

run_cmd recordBoundary "ACTUAL_COMPACT_POSITIVE_DENSITY_TO_BASE_L2_CLM_EXACT_VALUES_END"
#print axioms actual_measure_restrict_le_density_of_uniform_lower_bound
#print axioms actual_compact_positive_density_restrict_domination
#print axioms actual_compact_density_base_absolutelyContinuous
#print axioms actual_L2_compact_positive_density_to_base
#print axioms actualL2CompactDensityToBase
#print axioms actual_L2_compact_density_to_base_value

end ActualCompactDensityToBaseL2





section ActualCoverDensityAndZeroExtensionData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

def actualL2RestrictionZeroExtend
    {A : Type u} [MeasurableSpace A] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure A) (L : Set A) (hL : MeasurableSet L) :
    Lp F 2 (mu.restrict L) →L[ℝ] Lp F 2 mu :=
  (actual_L2_restriction_zero_extension (F := F) mu L hL).choose

theorem actual_L2_restriction_zero_extend_value
    {A : Type u} [MeasurableSpace A] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure A) (L : Set A) (hL : MeasurableSet L) (u : Lp F 2 (mu.restrict L)) :
    (fun x => actualL2RestrictionZeroExtend mu L hL u x) =ᵐ[mu] L.indicator (fun x => u x) :=
  ((actual_L2_restriction_zero_extension (F := F) mu L hL).choose_spec u).2

theorem actual_L2_restriction_zero_extend_norm
    {A : Type u} [MeasurableSpace A] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure A) (L : Set A) (hL : MeasurableSet L) (u : Lp F 2 (mu.restrict L)) :
    ‖actualL2RestrictionZeroExtend mu L hL u‖ = ‖u‖ :=
  ((actual_L2_restriction_zero_extension (F := F) mu L hL).choose_spec u).1

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)

local notation "Rho" => actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
  (S.metricData.normalConnections s)
local notation "CoverMeasure" => Measure.restrict (Measure.withDensity (volume : Measure (Model 4))
  (fun z => ENNReal.ofReal (Rho z))) L

def actualOriginalCoverDensityToVolume
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp F 2 CoverMeasure →L[ℝ] Lp F 2 ((volume : Measure (Model 4)).restrict L) :=
  actualL2CompactDensityToBase volume L hL Rho
    (actual_raw_positive_smooth_physical_cover_density S hGeom s).2.1
    (actual_raw_positive_smooth_physical_cover_density S hGeom s).1.continuous.continuousOn
    (fun x _ => (actual_raw_positive_smooth_physical_cover_density S hGeom s).2.2 x)

theorem actual_original_cover_density_to_volume_value
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Lp F 2 CoverMeasure) :
    (fun x => actualOriginalCoverDensityToVolume S hGeom s L hL u x) =ᵐ[
      (volume : Measure (Model 4)).restrict L] fun x => u x :=
  actual_L2_compact_density_to_base_value volume L hL Rho
    (actual_raw_positive_smooth_physical_cover_density S hGeom s).2.1
    (actual_raw_positive_smooth_physical_cover_density S hGeom s).1.continuous.continuousOn
    (fun x _ => (actual_raw_positive_smooth_physical_cover_density S hGeom s).2.2 x) u

include hGeom hL in
theorem actual_original_cover_density_base_absolutelyContinuous :
    (volume : Measure (Model 4)).restrict L ≪ CoverMeasure :=
  actual_compact_density_base_absolutelyContinuous volume L hL Rho
    (actual_raw_positive_smooth_physical_cover_density S hGeom s).2.1
    (actual_raw_positive_smooth_physical_cover_density S hGeom s).1.continuous.continuousOn
    (fun x _ => (actual_raw_positive_smooth_physical_cover_density S hGeom s).2.2 x)

run_cmd recordBoundary "ACTUAL_ORIGINAL_NORMALIZED_COVER_DENSITY_TO_VOLUME_AND_ZERO_EXTENSION_DATA_END"
#print axioms actualL2RestrictionZeroExtend
#print axioms actual_L2_restriction_zero_extend_value
#print axioms actual_L2_restriction_zero_extend_norm
#print axioms actualOriginalCoverDensityToVolume
#print axioms actual_original_cover_density_to_volume_value
#print axioms actual_original_cover_density_base_absolutelyContinuous

end ActualCoverDensityAndZeroExtensionData





section ActualDenseGeneratorCompactOperator

universe w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_compact_operator_of_dense_generator_bounded_images
    {A : Type u} {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : A → X) (he : DenseRange e) (J : X →L[ℝ] Y)
    (K : Set Y) (hK : IsCompact K)
    (hbound : ∀ a, ‖e a‖ ≤ 2 → J (e a) ∈ K) :
    IsCompactOperator (J : X → Y) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap (by norm_num : (0 : ℝ) < 1)).mpr
  refine ⟨K,hK,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hxn : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  obtain ⟨f,hfmem,hf⟩ := mem_closure_iff_seq_limit.mp (he x)
  have hnorm : Tendsto (fun n => ‖f n‖) atTop (𝓝 ‖x‖) := (continuous_norm.tendsto x).comp hf
  have hsmall : ∀ᶠ n in atTop, ‖f n‖ < 2 :=
    (tendsto_order.1 hnorm).2 2 (lt_of_le_of_lt hxn (by norm_num))
  have hin : ∀ᶠ n in atTop, J (f n) ∈ K := hsmall.mono fun n hn => by
    obtain ⟨a,ha⟩ := hfmem n
    rw [← ha]
    exact hbound a (by rw [ha]; exact hn.le)
  exact hK.isClosed.mem_of_tendsto ((J.continuous.tendsto x).comp hf) hin

run_cmd recordBoundary "ACTUAL_COMPACT_OPERATOR_FROM_DENSE_GENERATOR_BOUNDED_SMOOTH_IMAGE_CONTROL_END"
#print axioms actual_compact_operator_of_dense_generator_bounded_images
#check S4FourCoordinateLocalSmoothRellich.actual_four_coordinate_supported_smooth_rellich

end ActualDenseGeneratorCompactOperator



set_option maxHeartbeats 500000

theorem actual_smooth_compact_direction_norm_sum (u : (Model 4) → FullCoverMatrix)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Real.sqrt (∫ x : (Model 4), ‖fderiv ℝ u x‖ ^ 2 ∂volume) ≤
      ∑ i : Fin 4, (eLpNorm (fun x => fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 4) ℝ i))) 2 volume).toReal := by
  let d := fderiv ℝ u
  have hd : Continuous d := hu.continuous_fderiv (by simp)
  have hdc : HasCompactSupport d := HasCompactSupport.fderiv ℝ hc
  have hdm : MemLp d 2 volume := hd.memLp_of_hasCompactSupport hdc
  have hi : ∀ i : Fin 4, MemLp (fun x => d x ((EuclideanSpace.basisFun (Fin 4) ℝ i))) 2 volume := fun i =>
    (hd.clm_apply continuous_const).memLp_of_hasCompactSupport
      (by
        apply hdc.mono
        intro x hx
        by_contra h
        have he : d x = 0 := Function.notMem_support.mp h
        exact hx (by simp [he]))
  have hpoint (x : (Model 4)) : ‖d x‖ ≤ ∑ i : Fin 4, ‖d x ((EuclideanSpace.basisFun (Fin 4) ℝ i))‖ := by
    apply (d x).opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) (fun y => ?_)
    have hrep : (∑ i : Fin 4, y i • (EuclideanSpace.basisFun (Fin 4) ℝ i)) = y := by
      simpa [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
    conv_lhs => rw [← hrep, map_sum]
    calc
      ‖∑ i : Fin 4, (d x) (y i • (EuclideanSpace.basisFun (Fin 4) ℝ i))‖ ≤ ∑ i : Fin 4, ‖(d x) (y i • (EuclideanSpace.basisFun (Fin 4) ℝ i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 4, ‖y‖ * ‖d x ((EuclideanSpace.basisFun (Fin 4) ℝ i))‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y i) (norm_nonneg _)
      _ = (∑ i : Fin 4, ‖d x ((EuclideanSpace.basisFun (Fin 4) ℝ i))‖) * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]
  have hsumle : eLpNorm (fun x => ∑ i : Fin 4, ‖d x (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) 2 volume ≤
      ∑ i : Fin 4, eLpNorm (fun x => ‖d x (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) 2 volume := by
    have heq : (∑ i : Fin 4, fun x : Model 4 => ‖d x (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) =
        (fun x => ∑ i : Fin 4, ‖d x (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) := by
      funext x
      simp only [Finset.sum_apply]
    rw [← heq]
    exact
      (eLpNorm_sum_le (f := fun i : Fin 4 => fun x : Model 4 => ‖d x (EuclideanSpace.basisFun (Fin 4) ℝ i)‖)
        (s := Finset.univ) (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (Model 4))) (by norm_num))
  have hineq := (eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hdm.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] using hpoint x))).trans
    hsumle
  have ht : (eLpNorm d 2 volume).toReal ≤
      (∑ i : Fin 4, eLpNorm (fun x => ‖d x ((EuclideanSpace.basisFun (Fin 4) ℝ i))‖) 2 volume).toReal :=
    ENNReal.toReal_mono (by
      apply ENNReal.sum_ne_top.mpr
      intro i _
      exact (hi i).norm.eLpNorm_ne_top) hineq
  rw [ENNReal.toReal_sum (fun i _ => (hi i).norm.eLpNorm_ne_top)] at ht
  simp only [eLpNorm_norm _ (hi _).aestronglyMeasurable] at ht
  have heq' : (eLpNorm d 2 volume).toReal = Real.sqrt (∫ x : (Model 4), ‖d x‖ ^ 2 ∂volume) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hdm]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun x : (Model 4) => sq_nonneg ‖d x‖)) _)]
    rw [Real.sqrt_eq_rpow]
    congr 1
    norm_num
  rwa [heq'] at ht


run_cmd recordBoundary "ACTUAL_SMOOTH_COMPACT_DIRECTION_L2_FULL_DERIVATIVE_NORM_SUM_END"
#print axioms actual_smooth_compact_direction_norm_sum



section ActualDenseSmoothReadCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_compact_L2_read_of_dense_smooth_representatives
    {A : Type u} {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : A → X) (he : DenseRange e)
    (J : X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hrep : ∀ a, ∃ f : Model 4 → FullCoverMatrix,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Function.support f ⊆ L ∧
        (fun z => J (e a) z) =ᵐ[volume] f ∧
          ∀ i : Fin 4, (fun z => D i (e a) z) =ᵐ[volume]
            fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :
    IsCompactOperator (J : X → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) := by
  let M0 : ℝ := 2 * ‖J‖
  let M1 : ℝ := ∑ i : Fin 4, 2 * ‖D i‖
  have hM0 : 0 ≤ M0 := mul_nonneg (by norm_num) (norm_nonneg _)
  have hM1 : 0 ≤ M1 := Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (norm_nonneg _)
  let P : Set (Lp FullCoverMatrix 2 (volume : Measure (Model 4))) :=
    {v | ∃ f, ∃ hf : MemLp f 2 (volume : Measure (Model 4)),
      ContDiff ℝ ∞ f ∧ Function.support f ⊆ L ∧ ‖hf.toLp f‖ ≤ M0 ∧
        Real.sqrt (∫ z : Model 4, ‖fderiv ℝ f z‖ ^ 2 ∂volume) ≤ M1 ∧ v = hf.toLp f}
  have hP : IsCompact (closure P) :=
    (S4FourCoordinateLocalSmoothRellich.actual_four_coordinate_supported_smooth_rellich
      L M0 M1 hL hM0 hM1).2
  apply actual_compact_operator_of_dense_generator_bounded_images e he J (closure P) hP
  intro a ha
  apply subset_closure
  obtain ⟨f,hf,hfc,hfs,hJ,hD⟩ := hrep a
  have hfm : MemLp f 2 (volume : Measure (Model 4)) := hf.continuous.memLp_of_hasCompactSupport hfc
  have hJeq : J (e a) = hfm.toLp f := by
    apply Lp.ext
    exact hJ.trans hfm.coeFn_toLp.symm
  refine ⟨f,hfm,hf,hfs,?_,?_,hJeq⟩
  · calc
      ‖hfm.toLp f‖ = ‖J (e a)‖ := congrArg norm hJeq.symm
      _ ≤ ‖J‖ * ‖e a‖ := J.le_opNorm _
      _ ≤ ‖J‖ * 2 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ = M0 := mul_comm _ _
  · apply (actual_smooth_compact_direction_norm_sum f hf hfc).trans
    apply Finset.sum_le_sum
    intro i _
    calc
      (eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 volume).toReal =
          (eLpNorm (fun z => D i (e a) z) 2 volume).toReal :=
        congrArg ENNReal.toReal (eLpNorm_congr_ae (hD i).symm)
      _ = ‖D i (e a)‖ := rfl
      _ ≤ ‖D i‖ * ‖e a‖ := (D i).le_opNorm _
      _ ≤ ‖D i‖ * 2 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ = 2 * ‖D i‖ := mul_comm _ _

run_cmd recordBoundary "ACTUAL_DENSE_SMOOTH_REPRESENTATIVES_BOUNDED_VALUE_AND_DIRECTIONAL_READS_GIVE_COMPACT_OPERATOR_END"
#print axioms actual_compact_L2_read_of_dense_smooth_representatives

end ActualDenseSmoothReadCompactness





section ActualDenseSmoothWeakGraph

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_L2_smooth_compact_value_derivative_pair_mem_weakGraph
    (f : Model 4 → FullCoverMatrix) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (J : Lp FullCoverMatrix 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp FullCoverMatrix 2 (volume : Measure (Model 4)))
    (hJ : (fun z => J z) =ᵐ[volume] f)
    (hD : ∀ i : Fin 4, (fun z => D i z) =ᵐ[volume]
      fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :
    (J,D) ∈ weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let phi := hfc.toSchwartzMap hf
  let s := fromSchwartz (EuclideanSpace.basisFun (Fin 4) ℝ) phi
  have hv : J = value (EuclideanSpace.basisFun (Fin 4) ℝ) s := by
    apply Lp.ext
    exact hJ.trans (phi.coeFn_toLp 2 volume).symm
  have hd : ∀ i : Fin 4, D i = derivative (EuclideanSpace.basisFun (Fin 4) ℝ) i s := by
    intro i
    apply Lp.ext
    exact (hD i).trans (derivative_fromSchwartz_ae (EuclideanSpace.basisFun (Fin 4) ℝ) i phi).symm
  have heq : (J,D) = (s : Lp FullCoverMatrix 2 (volume : Measure (Model 4)) ×
      (Fin 4 → Lp FullCoverMatrix 2 (volume : Measure (Model 4)))) :=
    Prod.ext hv (funext hd)
  rw [heq]
  exact s.property

theorem actual_L2_dense_smooth_reads_mem_weakGraph
    {A : Type u} {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : A → X) (he : DenseRange e)
    (J : X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)))
    (hrep : ∀ a, ∃ f : Model 4 → FullCoverMatrix,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (fun z => J (e a) z) =ᵐ[volume] f ∧
        ∀ i : Fin 4, (fun z => D i (e a) z) =ᵐ[volume]
          fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (x : X) :
    (J x,fun i => D i x) ∈ weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let F := fun x : X => (J x,fun i => D i x)
  have hF : Continuous F := J.continuous.prodMk (continuous_pi fun i => (D i).continuous)
  have hc : IsClosed {x : X | F x ∈ weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)} :=
    (weakGraph_isClosed (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)).preimage hF
  have hgen : Set.range e ⊆ {x : X | F x ∈ weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)} := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨f,hf,hfc,hJ,hD⟩ := hrep a
    exact actual_L2_smooth_compact_value_derivative_pair_mem_weakGraph f hf hfc _ _ hJ hD
  exact (hc.closure_subset_iff.mpr hgen) (he x)

run_cmd recordBoundary "ACTUAL_DENSE_SMOOTH_READS_LIE_IN_ACTUAL_CLOSED_DISTRIBUTIONAL_FIRST_DERIVATIVE_GRAPH_END"
#print axioms actual_L2_smooth_compact_value_derivative_pair_mem_weakGraph
#print axioms actual_L2_dense_smooth_reads_mem_weakGraph

end ActualDenseSmoothWeakGraph



theorem actual_indicator_ae_eq_of_restrict_ae_and_zero_off
    {A : Type u} {F : Type v} [MeasurableSpace A] [Zero F]
    (mu : Measure A) (L : Set A) (hL : MeasurableSet L) (f g : A → F)
    (hfg : f =ᵐ[mu.restrict L] g) (hg : ∀ z, z ∉ L → g z = 0) :
    L.indicator f =ᵐ[mu] g := by
  apply ((ae_eq_restrict_iff_indicator_ae_eq hL).mp hfg).trans
  exact Eventually.of_forall fun z => by
    by_cases hz : z ∈ L
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz,hg z hz]
#print axioms actual_indicator_ae_eq_of_restrict_ae_and_zero_off




section ActualDenseLocalCutoffCompactWeakGraphFactory

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

theorem actual_dense_local_cutoff_compact_weak_graph_reads
    {A : Type u} {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : A → X) (he : DenseRange e)
    (U L : Set (Model 4)) (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)
    (J : X →L[ℝ] Lp FullCoverMatrix 2 ((volume : Measure (Model 4)).restrict L))
    (D : Fin 4 → X →L[ℝ] Lp FullCoverMatrix 2 ((volume : Measure (Model 4)).restrict L))
    (theta : A → Model 4 → FullCoverMatrix) (htheta : ∀ a, ContDiffOn ℝ ∞ (theta a) U)
    (hJ : ∀ a, (fun z => J (e a) z) =ᵐ[(volume : Measure (Model 4)).restrict L] theta a)
    (hD : ∀ a i, (fun z => D i (e a) z) =ᵐ[(volume : Measure (Model 4)).restrict L]
      fun z => fderiv ℝ (theta a) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :
    ∃ Jc : X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
    ∃ Dc : Fin 4 → X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
      IsCompactOperator (Jc : X → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) ∧
      (∀ x, (Jc x,fun i => Dc i x) ∈
        weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)) ∧
      ∀ a, (fun z => Jc (e a) z) =ᵐ[volume] (fun z => chi z • theta a z) ∧
        ∀ i, (fun z => Dc i (e a) z) =ᵐ[volume]
          fun z => fderiv ℝ (fun w => chi w • theta a w) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let E := actualL2RestrictionZeroExtend (F := FullCoverMatrix) volume L hL.isClosed.measurableSet
  let Q := actualL2CompactScalarMultiplier (F := FullCoverMatrix) volume L hL chi hchi.continuous.continuousOn
  let Qd (i : Fin 4) := actualL2CompactScalarMultiplier (F := FullCoverMatrix) volume L hL
    (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (((hchi.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
  let Jc := E.comp (Q.comp J)
  let Dc (i : Fin 4) := E.comp ((Q.comp (D i)) + (Qd i).comp J)
  have hv (x : X) : (fun z => Jc x z) =ᵐ[volume]
      L.indicator (fun z => chi z • J x z) := by
    apply (actual_L2_restriction_zero_extend_value volume L hL.isClosed.measurableSet (Q (J x))).trans
    exact (ae_eq_restrict_iff_indicator_ae_eq hL.isClosed.measurableSet).mp
      (actual_L2_compact_scalar_multiplier_value volume L hL chi hchi.continuous.continuousOn (J x))
  have hd (i : Fin 4) (x : X) : (fun z => Dc i x z) =ᵐ[volume]
      L.indicator (fun z => chi z • D i x z +
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ i) • J x z) := by
    apply (actual_L2_restriction_zero_extend_value volume L hL.isClosed.measurableSet
      (Q (D i x) + Qd i (J x))).trans
    apply (ae_eq_restrict_iff_indicator_ae_eq hL.isClosed.measurableSet).mp
    filter_upwards [Lp.coeFn_add (Q (D i x)) (Qd i (J x)),
      actual_L2_compact_scalar_multiplier_value volume L hL chi hchi.continuous.continuousOn (D i x),
      actual_L2_compact_scalar_multiplier_value volume L hL
        (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (((hchi.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn) (J x)]
      with z hadd hq hqd
    simp only [Pi.add_apply] at hadd
    rw [hadd,hq,hqd]
  have hchic : HasCompactSupport chi := hL.of_isClosed_subset (isClosed_tsupport chi) hchiL
  have hchiU : tsupport chi ⊆ U := hchiL.trans hLU
  have hsmooth (a : A) := full_cover_compact_cutoff_product_smooth U hU
    (theta a) (htheta a) chi hchi hchic hchiU
  have hvc (a : A) : (fun z => Jc (e a) z) =ᵐ[volume] fun z => chi z • theta a z := by
    apply (hv (e a)).trans
    apply actual_indicator_ae_eq_of_restrict_ae_and_zero_off volume L hL.isClosed.measurableSet
    · filter_upwards [hJ a] with z hz
      rw [hz]
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hchiL h)),zero_smul]
  have hdc (a : A) (i : Fin 4) : (fun z => Dc i (e a) z) =ᵐ[volume]
      fun z => fderiv ℝ (fun w => chi w • theta a w) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    apply (hd i (e a)).trans
    apply actual_indicator_ae_eq_of_restrict_ae_and_zero_off volume L hL.isClosed.measurableSet
    · filter_upwards [hJ a,hD a i,ae_restrict_mem hL.isClosed.measurableSet] with z hzJ hzD hzL
      rw [hzD,hzJ]
      have hh := congrArg (fun B => B (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ((hsmooth a).2.2.2.1 z (hLU hzL))
      exact hh.symm
    · intro z hz
      exact Function.notMem_support.mp (fun h => hz (hchiL ((hsmooth a).2.2.2.2 i h)))
  have hrep (a : A) : ∃ f : Model 4 → FullCoverMatrix,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Function.support f ⊆ L ∧
        (fun z => Jc (e a) z) =ᵐ[volume] f ∧
          ∀ i : Fin 4, (fun z => Dc i (e a) z) =ᵐ[volume]
            fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    refine ⟨fun z => chi z • theta a z,(hsmooth a).1,(hsmooth a).2.1,?_,hvc a,hdc a⟩
    exact (subset_tsupport _).trans ((hsmooth a).2.2.1.trans hchiL)
  refine ⟨Jc,Dc,actual_compact_L2_read_of_dense_smooth_representatives e he Jc Dc L hL hrep,?_,?_⟩
  · intro x
    apply actual_L2_dense_smooth_reads_mem_weakGraph e he Jc Dc ?_ x
    intro a
    exact ⟨fun z => chi z • theta a z,(hsmooth a).1,(hsmooth a).2.1,hvc a,hdc a⟩
  · intro a
    exact ⟨hvc a,hdc a⟩

run_cmd recordBoundary "ACTUAL_DENSE_LOCAL_CUTOFF_CONSTRUCTS_COMPACT_VALUE_READ_AND_CLOSED_DISTRIBUTIONAL_WEAK_GRAPH_END"
#print axioms actual_dense_local_cutoff_compact_weak_graph_reads

end ActualDenseLocalCutoffCompactWeakGraphFactory







section ActualOriginalSourceHigherLocalCutoffCompactWeakGraph

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_source_higher_local_cutoff_compact_weak_graph
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)
    (beta : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4) :
    ∃ Jc : X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
    ∃ Dc : Fin 4 → X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)),
      IsCompactOperator (Jc : X → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) ∧
      (∀ x, (Jc x,fun i => Dc i x) ∈
        weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)) ∧
      ∀ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k →₀ ℝ,
        let theta := fun z => originalAdjointMatrixReadLinear
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
            (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
            (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property z
            (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
        (fun z => Jc (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume]
          (fun z => chi z • theta z) ∧
        ∀ i, (fun z => Dc i (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume]
          fun z => fderiv ℝ (fun w => chi w • theta w) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j) => Model 4)
        ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j) => Model 4)
        ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedSpace
  let InputCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint k
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let J := actualOriginalSourceHigherCoverMatrixRead S k SX hSX hGeom hP j hj s L hL hLU X IX beta
  let D := fun i => actualOriginalSourceHigherCoverMatrixDerivativeRead S k SX hSX hGeom hP j hj s L hL hLU X IX beta i
  let V := actualOriginalCoverDensityToVolume (F := FullCoverMatrix) S hGeom s L hL
  let Jv := V.comp J
  let Dv := fun i => V.comp (D i)
  let T := actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s
  let f := fun (c : InputCore →₀ ℝ) z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank 1 j) (T c).val (T c).property z
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))
  let A := LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear
  let theta := fun (c : InputCore →₀ ℝ) z => A (f c z)
  have hf (c : InputCore →₀ ℝ) : ContDiffOn ℝ ∞ (f c) U :=
    (actualFixedTensorEvaluation (CovariantSobolev.tensorRank 1 j)
      (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))).contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank 1 j) (T c).val (T c).property)
  have htheta (c : InputCore →₀ ℝ) : ContDiffOn ℝ ∞ (theta c) U := A.contDiff.comp_contDiffOn (hf c)
  have hdiff (c : InputCore →₀ ℝ) (z : Model 4) (hz : z ∈ U) (i : Fin 4) :
      A (fderiv ℝ (f c) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
        fderiv ℝ (theta c) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    have hd := ((hf c).contDiffAt
      ((ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).mem_nhds hz)).differentiableAt
      (by simp)
    exact (congrArg (fun B => B (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (A.hasFDerivAt.comp z hd.hasFDerivAt).fderiv).symm
  apply actual_dense_local_cutoff_compact_weak_graph_reads
    (actualOriginalSourceCoefficientMap S k SX hSX X IX)
    (actual_original_source_coefficient_denseRange S k SX hSX X IX)
    U L (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    hL hLU chi hchi hchiL Jv Dv theta htheta
  · intro c
    apply (actual_original_cover_density_to_volume_value S hGeom s L hL
      (J (actualOriginalSourceCoefficientMap S k SX hSX X IX c))).trans
    exact (actual_original_cover_density_base_absolutelyContinuous S hGeom s L hL).ae_eq
      (actual_original_source_higher_cover_matrix_read_coeff_ae
        S k SX hSX hGeom hP j hj s L hL hLU X IX beta c)
  · intro c i
    apply (actual_original_cover_density_to_volume_value S hGeom s L hL
      (D i (actualOriginalSourceCoefficientMap S k SX hSX X IX c))).trans
    have ha := (actual_original_cover_density_base_absolutelyContinuous S hGeom s L hL).ae_eq
      (actual_original_source_higher_cover_matrix_derivative_read_coeff_ae
        S k SX hSX hGeom hP j hj s L hL hLU X IX beta i c)
    filter_upwards [ha,ae_restrict_mem hL.isClosed.measurableSet] with z hz hzL
    exact hz.trans (hdiff c z (hLU hzL) i)

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_ALL_LOWER_NATIVE_JET_CUTOFF_COMPACT_READS_IN_SAME_CLOSED_WEAK_GRAPH_END"
#print axioms actual_original_source_higher_local_cutoff_compact_weak_graph

end ActualOriginalSourceHigherLocalCutoffCompactWeakGraph







section ActualOriginalSourceHigherCutoffWeakH1Data

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
variable (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)
variable (beta : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4)

local notation "Reads" => actual_original_source_higher_local_cutoff_compact_weak_graph
  S k SX hSX hGeom hP j hj s L hL hLU X IX chi hchi hchiL beta

def actualOriginalSourceHigherCompactMatrixRead :
    X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)) := (Reads).choose

def actualOriginalSourceHigherCompactMatrixDerivativeRead :
    Fin 4 → X →L[ℝ] Lp FullCoverMatrix 2 (volume : Measure (Model 4)) := (Reads).choose_spec.choose

local notation "Jc" => actualOriginalSourceHigherCompactMatrixRead
  S k SX hSX hGeom hP j hj s L hL hLU X IX chi hchi hchiL beta
local notation "Dc" => actualOriginalSourceHigherCompactMatrixDerivativeRead
  S k SX hSX hGeom hP j hj s L hL hLU X IX chi hchi hchiL beta

theorem actual_original_source_higher_compact_matrix_read_isCompactOperator :
    IsCompactOperator (Jc : X → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) :=
  (Reads).choose_spec.choose_spec.1

theorem actual_original_source_higher_compact_reads_mem_weakGraph (x : X) :
    (Jc x,fun i => Dc i x) ∈
      weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  (Reads).choose_spec.choose_spec.2.1 x

def actualOriginalSourceHigherCutoffWeakH1Read :
    X →L[ℝ] WeakH1 (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  ((Jc).prod (ContinuousLinearMap.pi fun i => Dc i)).codRestrict
    ((weakGraph (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)).toSubmodule.restrictScalars ℝ)
    (fun x => actual_original_source_higher_compact_reads_mem_weakGraph
      S k SX hSX hGeom hP j hj s L hL hLU X IX chi hchi hchiL beta x)

local notation "W" => actualOriginalSourceHigherCutoffWeakH1Read
  S k SX hSX hGeom hP j hj s L hL hLU X IX chi hchi hchiL beta

theorem actual_original_source_higher_cutoff_weak_h1_read_value (x : X) :
    value (EuclideanSpace.basisFun (Fin 4) ℝ) (W x) = Jc x := rfl

theorem actual_original_source_higher_cutoff_weak_h1_read_derivative (i : Fin 4) (x : X) :
    derivative (EuclideanSpace.basisFun (Fin 4) ℝ) i (W x) = Dc i x := rfl

theorem actual_original_source_higher_cutoff_weak_h1_read_coeff_values
    (c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint k →₀ ℝ) :
    let theta := fun z => originalAdjointMatrixReadLinear
      (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property z
        (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))
    (fun z => value (EuclideanSpace.basisFun (Fin 4) ℝ)
      (W (actualOriginalSourceCoefficientMap S k SX hSX X IX c)) z) =ᵐ[volume]
        (fun z => chi z • theta z) ∧
    ∀ i, (fun z => derivative (EuclideanSpace.basisFun (Fin 4) ℝ) i
      (W (actualOriginalSourceCoefficientMap S k SX hSX X IX c)) z) =ᵐ[volume]
        fun z => fderiv ℝ (fun w => chi w • theta w) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) :=
  (Reads).choose_spec.choose_spec.2.2 c

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_ALL_LOWER_JET_CUTOFF_COMPLETE_WEAK_H1_DATA_SAME_VALUES_AND_COMPACT_VALUE_END"
#print axioms actualOriginalSourceHigherCompactMatrixRead
#print axioms actualOriginalSourceHigherCompactMatrixDerivativeRead
#print axioms actual_original_source_higher_compact_matrix_read_isCompactOperator
#print axioms actual_original_source_higher_compact_reads_mem_weakGraph
#print axioms actualOriginalSourceHigherCutoffWeakH1Read
#print axioms actual_original_source_higher_cutoff_weak_h1_read_value
#print axioms actual_original_source_higher_cutoff_weak_h1_read_derivative
#print axioms actual_original_source_higher_cutoff_weak_h1_read_coeff_values

end ActualOriginalSourceHigherCutoffWeakH1Data







section ActualFinitePiCompactRead

theorem actual_finite_pi_compact_operator
    {I : Type} [Finite I] {X : Type v} [Zero X] [TopologicalSpace X]
    {Y : Type u} [TopologicalSpace Y]
    (J : I → X → Y) (hJ : ∀ i, IsCompactOperator (J i)) :
    IsCompactOperator (fun x i => J i x) := by
  classical
  choose K hK hmem using hJ
  refine ⟨Set.pi Set.univ K,isCompact_univ_pi hK,?_⟩
  filter_upwards [Filter.eventually_all.mpr hmem] with x hx
  exact fun i _ => hx i

#print axioms actual_finite_pi_compact_operator

end ActualFinitePiCompactRead





section ActualOriginalLowerJetFiniteCompactRead

open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

abbrev actualOriginalLowerJetReadIndex (k : ℕ) : Type :=
  Σ j : Fin k, Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
variable (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchiL : tsupport chi ⊆ L)

local notation "Index" => actualOriginalLowerJetReadIndex k

def actualOriginalSourceAllLowerJetCompactRead :
    X →L[ℝ] (Index → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin k,
    Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4))
  exact ContinuousLinearMap.pi fun t => actualOriginalSourceHigherCompactMatrixRead
    S k SX hSX hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU X IX chi hchi hchiL t.2

theorem actual_original_source_all_lower_jet_read_isCompactOperator :
    IsCompactOperator (actualOriginalSourceAllLowerJetCompactRead
      S k SX hSX hGeom hP s L hL hLU X IX chi hchi hchiL :
        X → Index → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin k,
    Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4))
  apply actual_finite_pi_compact_operator
  intro t
  exact actual_original_source_higher_compact_matrix_read_isCompactOperator
    S k SX hSX hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU X IX chi hchi hchiL t.2

def actualOriginalSourceAllLowerJetWeakH1Read :
    X →L[ℝ] (Index → WeakH1 (F := FullCoverMatrix) (EuclideanSpace.basisFun (Fin 4) ℝ)) := by
  let _ : Fintype Index := inferInstanceAs (Fintype (Σ j : Fin k,
    Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4))
  exact ContinuousLinearMap.pi fun t => actualOriginalSourceHigherCutoffWeakH1Read
    S k SX hSX hGeom hP t.1.val (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU X IX chi hchi hchiL t.2

theorem actual_original_source_all_lower_jet_weak_h1_value (x : X) (t : Index) :
    value (EuclideanSpace.basisFun (Fin 4) ℝ)
      (actualOriginalSourceAllLowerJetWeakH1Read S k SX hSX hGeom hP s L hL hLU X IX chi hchi hchiL x t) =
    actualOriginalSourceAllLowerJetCompactRead S k SX hSX hGeom hP s L hL hLU X IX chi hchi hchiL x t := rfl

theorem actual_original_source_all_lower_jet_compact_read_component (x : X) (t : Index) :
    actualOriginalSourceAllLowerJetCompactRead S k SX hSX hGeom hP s L hL hLU X IX chi hchi hchiL x t =
      actualOriginalSourceHigherCompactMatrixRead S k SX hSX hGeom hP t.1.val
        (Nat.succ_le_iff.mpr t.1.isLt) s L hL hLU X IX chi hchi hchiL t.2 x := rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOURCE_ALL_LOWER_JET_FINITE_COMPONENTS_SIMULTANEOUS_COMPACT_L2_AND_WEAK_H1_READS_END"
#print axioms actualOriginalLowerJetReadIndex
#print axioms actualOriginalSourceAllLowerJetCompactRead
#print axioms actual_original_source_all_lower_jet_read_isCompactOperator
#print axioms actualOriginalSourceAllLowerJetWeakH1Read
#print axioms actual_original_source_all_lower_jet_weak_h1_value
#print axioms actual_original_source_all_lower_jet_compact_read_component

end ActualOriginalLowerJetFiniteCompactRead




end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
