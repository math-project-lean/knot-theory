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



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeDescent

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



section ActualNativeJetLocality

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/- Local zero germs force literal original iterated covariant jets to vanish.
The vector fields can be arbitrary: their regularity is not smuggled into
the induction, since every section differentiated here has a zero germ. -/
omit [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] in
theorem actual_iterated_covariant_jet_zero_on_open
    (g : SmoothMetric (n := n) M) (D : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (U : Set M) (hU : IsOpen U) (hT : ∀ q ∈ U, T q = 0) :
    ∀ (k : ℕ) (X : Fin (CovariantSobolev.tensorRank p k) →
      CovariantSobolev.VectorField (n := n) (M := M)) (q : M), q ∈ U →
      CovariantSobolev.iteratedCovariantJet F g D T k X q = 0 := by
  intro k
  induction k with
  | zero =>
    intro X q hq
    change T q (fun i => X i q) = 0
    rw [hT q hq]
    exact zero_apply _
  | succ k ih =>
    intro X q hq
    change Fin (CovariantSobolev.tensorRank p k + 1) →
      CovariantSobolev.VectorField (n := n) (M := M) at X
    let Y : Fin (CovariantSobolev.tensorRank p k) →
        CovariantSobolev.VectorField (n := n) (M := M) := fun i => X i.succ
    have hsection : ∀ᶠ r in 𝓝 q,
        CovariantSobolev.iteratedCovariantJet F g D T k Y r = (0 : V r) := by
      filter_upwards [hU.mem_nhds hq] with r hr
      exact ih Y r hr
    have htotal :
        (fun r => (⟨r, CovariantSobolev.iteratedCovariantJet F g D T k Y r⟩ : TotalSpace F V))
          =ᶠ[𝓝 q] (fun r => (⟨r, (0 : V r)⟩ : TotalSpace F V)) := by
      filter_upwards [hsection] with r hr
      rw [hr]
    have hzeroMD : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F))
        (fun r => (⟨r, (0 : V r)⟩ : TotalSpace F V)) q := mdifferentiableAt_zeroSection ..
    have hlocal := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hzeroMD.congr_of_eventuallyEq htotal) hzeroMD
      (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 q) hsection
    have hDzero : D (fun r => (0 : V r)) q = 0 := D.isCovariantDerivativeOnUniv.zero
    change D (fun r => CovariantSobolev.iteratedCovariantJet F g D T k Y r) q (X 0 q) -
      ∑ i : Fin (CovariantSobolev.tensorRank p k),
        CovariantSobolev.iteratedCovariantJet F g D T k
          (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X 0))) q = 0
    rw [hlocal, hDzero]
    simp only [zero_apply, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ => ih _ q hq

theorem actual_native_jet_at_zero_on_open
    (g : SmoothMetric (n := n) M) (D : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (U : Set M) (hU : IsOpen U) (hT : ∀ q ∈ U, T q = 0)
    (k : ℕ) (q : M) (hq : q ∈ U)
    (v : Fin (CovariantSobolev.tensorRank p k) → TangentSpace (𝓡 n) q) :
    CovariantSobolev.jetAt F g D T k q v = 0 :=
  actual_iterated_covariant_jet_zero_on_open F g D T U hU hT k _ q hq

theorem actual_native_weighted_jet_zero_on_open
    (g : SmoothMetric (n := n) M) (D : CovariantDerivative (𝓡 n) F V)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (U : Set M) (hU : IsOpen U) (hT : ∀ q ∈ U, T q = 0)
    (k : ℕ) (q : M) (hq : q ∈ U) :
    CovariantSobolev.weightedJet F g D b weight T k q = 0 := by
  ext index
  change weight q * CovariantSobolev.metricFiberCoefficient F b q
    (CovariantSobolev.jetAt F g D T k q (fun j => CovariantSobolev.metricFrame g q (index.1 j))) index.2 = 0
  rw [actual_native_jet_at_zero_on_open F g D T U hU hT k q hq]
  simp [CovariantSobolev.metricFiberCoefficient]

theorem actual_native_weighted_jet_zero_off_closed_support
    (g : SmoothMetric (n := n) M) (D : CovariantDerivative (𝓡 n) F V)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (L : Set M) (hL : IsClosed L) (hT : ∀ q ∉ L, T q = 0)
    (k : ℕ) (q : M) (hq : q ∉ L) :
    CovariantSobolev.weightedJet F g D b weight T k q = 0 :=
  actual_native_weighted_jet_zero_on_open F g D b weight T Lᶜ hL.isOpen_compl hT k q hq

run_cmd recordBoundary "ACTUAL_NATIVE_ITERATED_JET_ZERO_LOCALITY_AND_WEIGHTED_JET_SUPPORT_END"
#print axioms actual_iterated_covariant_jet_zero_on_open
#print axioms actual_native_jet_at_zero_on_open
#print axioms actual_native_weighted_jet_zero_on_open
#print axioms actual_native_weighted_jet_zero_off_closed_support

theorem actual_native_weighted_jet_tsupport_subset_closed
    (g : SmoothMetric (n := n) M) (D : CovariantDerivative (𝓡 n) F V)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (L : Set M) (hL : IsClosed L) (hT : ∀ q ∉ L, T q = 0) (k : ℕ) :
    tsupport (CovariantSobolev.weightedJet F g D b weight T k) ⊆ L := by
  apply closure_minimal ?_ hL
  intro q hq
  by_contra hnot
  exact hq (actual_native_weighted_jet_zero_off_closed_support F g D b weight T L hL hT k q hnot)

theorem actual_native_weighted_jet_has_compact_support [T2Space M]
    (g : SmoothMetric (n := n) M) (D : CovariantDerivative (𝓡 n) F V)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (L : Set M) (hL : IsCompact L) (hT : ∀ q ∉ L, T q = 0) (k : ℕ) :
    HasCompactSupport (CovariantSobolev.weightedJet F g D b weight T k) :=
  HasCompactSupport.intro hL
    (actual_native_weighted_jet_zero_off_closed_support F g D b weight T L hL.isClosed hT k)

run_cmd recordBoundary "ACTUAL_NATIVE_WEIGHTED_JET_SAME_CLOSED_AND_COMPACT_SUPPORT_END"
#print axioms actual_native_weighted_jet_tsupport_subset_closed
#print axioms actual_native_weighted_jet_has_compact_support

end ActualNativeJetLocality


section ActualNativeJetNormContinuity

set_option backward.isDefEq.respectTransparency false

theorem actual_original_native_smooth_jet_norm_continuous
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {r p : ℕ}
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → ∀ k : ℕ,
      Continuous (fun q => ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        g D.val b (fun _ => 1) T k q‖) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro g A D r p b T hT k
  let W := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
  have hW : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel W :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k
  let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  have hread (q : ASDGeometry.Complement G) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k q =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q b (W q) := by
    simpa only [one_smul] using LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k q (W q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT k q).symm
  apply continuous_iff_continuousAt.mpr
  intro q
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hbase : q ∈ t.baseSet := mem_baseSet_trivializationAt _ _ q
  have hdom : AdjointTensorChartReadout.chartDomain E J q ∈ 𝓝 (e q) := by
    apply Filter.inter_mem
    · exact (isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)
    · exact (continuousAt_extChartAt_symm q).preimage_mem_nhds
        (by simpa only [extChartAt_to_inv] using t.open_baseSet.mem_nhds hbase)
  have hreadCont : ContinuousAt (AdjointTensorChartReadout.localReadout E J g q bF W) (e q) :=
    (AdjointTensorChartReadout.localReadout_smooth E J g q bF W hW).continuousOn.continuousAt hdom
  have hlocal : ContinuousAt
      (fun r => ‖AdjointTensorChartReadout.localReadout E J g q bF W (e r)‖) q :=
    hreadCont.norm.comp (continuousAt_extChartAt q)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 4) q,
    t.open_baseSet.mem_nhds hbase] with x hx hxt
  have hzx : e x ∈ AdjointTensorChartReadout.chartDomain E J q := by
    refine ⟨e.map_source hx,?_⟩
    change e.symm (e x) ∈ t.baseSet
    rw [e.left_inv hx]
    exact hxt
  have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g q bF b W (e x) hzx
  rw [e.left_inv hx] at hn
  rw [hread x]
  exact hn.symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_WEIGHTED_JET_INTRINSIC_NORM_CONTINUITY_END"
#print axioms actual_original_native_smooth_jet_norm_continuous

end ActualNativeJetNormContinuity


section ActualNativeJetL2

set_option backward.isDefEq.respectTransparency false

theorem actual_native_metric_volume_is_locally_finite
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g mu → IsLocallyFiniteMeasure mu := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g mu hmu
  refine ⟨fun q => ?_⟩
  let e := extChartAt (𝓡 4) q
  let z := e q
  obtain ⟨R,hR,hRT⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds (mem_extChartAt_target q))
  let radius := R / 2
  have hr : 0 < radius := half_pos hR
  have hcT : Metric.closedBall z radius ⊆ e.target := by
    intro x hx
    exact hRT (lt_of_le_of_lt hx (half_lt_self hR))
  have hbT : Metric.ball z radius ⊆ e.target := Metric.ball_subset_closedBall.trans hcT
  let V := e.source ∩ e ⁻¹' Metric.ball z radius
  have hV : V ∈ 𝓝 q := Filter.inter_mem
    (extChartAt_source_mem_nhds (I := 𝓡 4) q)
    ((continuousAt_extChartAt (I := 𝓡 4) q).preimage_mem_nhds (Metric.ball_mem_nhds z hr))
  refine ⟨V,hV,?_⟩
  let rho := AdjointCoordinateDensity.density G g q
  obtain ⟨C,hC⟩ := (isCompact_closedBall z radius).exists_bound_of_continuousOn
    ((AdjointCoordinateDensity.density_contDiffOn g q).continuousOn.mono hcT)
  have hrhoC : ∀ x ∈ Metric.ball z radius, rho x ≤ C := by
    intro x hx
    exact (le_abs_self (rho x)).trans (by simpa only [Real.norm_eq_abs] using hC x (Metric.ball_subset_closedBall hx))
  have he : AEMeasurable e (mu.restrict V) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source q mu).mono_measure
      (Measure.restrict_mono_set mu Set.inter_subset_left)
  have hmap := MetricVolumeChartRestriction.metricVolume_map_restrict_open g q mu hmu
    (Metric.ball z radius) Metric.isOpen_ball hbT
  have hmass : mu V = ∫⁻ x in Metric.ball z radius, ENNReal.ofReal (rho x) := by
    calc
      mu V = (Measure.map e (mu.restrict V)) Set.univ := by
        rw [Measure.map_apply_of_aemeasurable he MeasurableSet.univ]
        simp
      _ = (((volume : Measure (Model 4)).restrict (Metric.ball z radius)).withDensity
          (fun x => ENNReal.ofReal (rho x))) Set.univ :=
        congrArg (fun eta : Measure (Model 4) => eta Set.univ) hmap
      _ = _ := by rw [withDensity_apply _ MeasurableSet.univ]; simp
  rw [hmass]
  have hbound : (∫⁻ x in Metric.ball z radius, ENNReal.ofReal (rho x)) ≤
      ENNReal.ofReal C * volume (Metric.ball z radius) := by
    calc
      (∫⁻ x in Metric.ball z radius, ENNReal.ofReal (rho x)) ≤
          ∫⁻ _ in Metric.ball z radius, ENNReal.ofReal C :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet
          (fun x hx => ENNReal.ofReal_le_ofReal (hrhoC x hx))
      _ = _ := setLIntegral_const _ _
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall z radius).measure_lt_top))

run_cmd recordBoundary "ACTUAL_NATIVE_METRIC_VOLUME_LOCAL_FINITENESS_FROM_ORIGINAL_VOLUME_CONDITION_END"
#print axioms actual_native_metric_volume_is_locally_finite


theorem actual_original_compact_native_smooth_jet_norm_memLp
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) → ∀ k : ℕ,
      MemLp (fun q => ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T k q‖)
        2 S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.completion.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  let : IsLocallyFiniteMeasure S.measure := actual_native_metric_volume_is_locally_finite
    S.completion S.metricData.metric S.measure hGeom.volume
  intro p T hT L hL hzero k
  have hc := actual_original_native_smooth_jet_norm_continuous S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint ASDDomains.coefficientBasis T hT k
  have hs : HasCompactSupport (fun q => ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T k q‖) := by
    apply HasCompactSupport.intro hL
    intro q hq
    rw [actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T L hL.isClosed hzero k q hq]
    exact norm_zero
  exact hc.memLp_of_hasCompactSupport hs

theorem actual_original_compact_native_smooth_borel_jet_memLp
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ {r p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) → ∀ k : ℕ,
      MemLp (AdjointHigherJetReadout.jetReadout S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint bF T hT k) 2 S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro r p bF T hT L hL hzero k
  have hn := actual_original_compact_native_smooth_jet_norm_memLp S hGeom T hT L hL hzero k
  apply hn.congr_norm (AdjointHigherJetReadout.jetReadout_stronglyMeasurable
    S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint bF T hT k).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro q
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    (AdjointHigherJetReadout.jetReadout_norm_oldWeightedJet S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint bF ASDDomains.coefficientBasis T hT k q).symm

run_cmd recordBoundary "ACTUAL_COMPACT_NATIVE_JET_EXACT_NORM_L2_AND_BOREL_READOUT_L2_END"
#print axioms actual_original_compact_native_smooth_jet_norm_memLp
#print axioms actual_original_compact_native_smooth_borel_jet_memLp
end ActualNativeJetL2


section ActualRawCoverReadNativeNorm

set_option backward.isDefEq.respectTransparency false

theorem actual_native_tensor_HS_le_actual_raw_cover_read_on_compact
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p r : ℕ)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : ASDAdjoint.CovariantTensor S.bundle p)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
        b (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))‖ ≤
        C ^ p * ‖actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p T z.val‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨C,hC,hinverse⟩ := actual_raw_cover_frame_inverse_uniform_compact_bound S hGeom s L hL
  refine ⟨2*C,by linarith,?_⟩
  intro p r b T z hz
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let f := actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p T z.val
  have hf : ∀ alpha : Fin p → Fin 4,
      ‖PhysicalTangentMetric.PhysicalTangent.physicalTensor S.metricData.metric q (T q)
        (fun j => CFCMetricReadout.originalMetricONB S.metricData.metric q (alpha j))‖ ≤ ‖f‖ * C ^ p := by
    intro alpha
    let w := fun j => CFCMetricReadout.originalMetricONB S.metricData.metric q (alpha j)
    let v := fun j => (actualPhysicalCoverFrameEquiv S hGeom s z).symm (w j)
    have hv (j : Fin p) : ‖v j‖ ≤ C := by
      have hw : ‖w j‖ = 1 := (CFCMetricReadout.originalMetricONB S.metricData.metric q).norm_eq_one (alpha j)
      calc
        ‖v j‖ ≤ C * ‖w j‖ := hinverse z hz (w j)
        _ = C := by rw [hw,mul_one]
    have hvalue : f v = (S.atlas.charts s).fiberIsometry z
        (PhysicalTangentMetric.PhysicalTangent.physicalTensor S.metricData.metric q (T q) w) := by
      rw [actual_original_native_tensor_raw_cover_read_apply,
        PhysicalTangentMetric.PhysicalTangent.physicalTensor_apply]
      congr 1
      apply congrArg (T q)
      funext j
      exact actual_physical_cover_frame_inverse_native_value S hGeom s z (w j)
    have hnorm := f.le_opNorm_mul_prod_of_le hv
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
    rw [hvalue,LinearIsometryEquiv.norm_map] at hnorm
    exact hnorm
  have h := actual_raw_tensor_HS_le_uniform_physical_ONB_bound S q b (T q) (‖f‖ * C ^ p)
    (mul_nonneg (norm_nonneg f) (pow_nonneg (le_trans zero_le_one hC) _)) hf
  calc
    _ ≤ (2 : ℝ) ^ p * (‖f‖ * C ^ p) := h
    _ = (2*C) ^ p * ‖f‖ := by rw [mul_pow]; ring

run_cmd recordBoundary "ACTUAL_NATIVE_TENSOR_HS_BOUND_FROM_EXACT_RAW_COVER_READ_NO_ORBIFOLD_HYPOTHESIS_END"
#print axioms actual_native_tensor_HS_le_actual_raw_cover_read_on_compact

end ActualRawCoverReadNativeNorm


set_option synthInstance.maxHeartbeats 100000 in
theorem full_cover_tensor_fixed_evaluation_fderiv
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (z : Model 4) (v : Fin p → Model 4) (w : Model 4) (h : DifferentiableAt ℝ theta z) :
    fderiv ℝ (fun x => theta x v) z w = (fderiv ℝ theta z w) v := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model 4) F v
  have he := (L.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  exact congrArg (fun T => T w) he

set_option synthInstance.maxHeartbeats 100000 in
theorem full_cover_tensor_reconstruct_uniform_norm_bound
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ a : (Fin p → Fin 4) → F,
      ‖fullCoverTensorReconstruct p a‖ ≤ R*‖a‖ := by
  obtain ⟨R,hR,hbound⟩ := (fullCoverTensorReconstruct (F := F) p).isBoundedLinearMap.bound
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro a
  exact (hbound a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a))

run_cmd recordBoundary "ACTUAL_GENERIC_COVER_TENSOR_FIXED_EVALUATION_AND_RECONSTRUCTION_BOUND_END"
#print axioms full_cover_tensor_fixed_evaluation_fderiv
#print axioms full_cover_tensor_reconstruct_uniform_norm_bound


section ActualNativeFirstJetRawCoverIdentity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

def actualOriginalCoverFirstJetTensor
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (z : Model 4) : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel :=
  fullCoverTensorReconstruct (p+1) fun alpha =>
    (fderiv ℝ theta z (EuclideanSpace.basisFun (Fin 4) ℝ (alpha 0)))
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j.succ)) +
      B z (EuclideanSpace.basisFun (Fin 4) ℝ (alpha 0))
        (theta z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j.succ))) -
      ∑ j : Fin p, ∑ o : Fin 4, CovariantSobolev.christoffel
        (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
          (hGeom.metric.2.1.2.1 s)) (0 : Model 4) z o (alpha 0) (alpha j.succ) •
        theta z (Function.update (fun k => EuclideanSpace.basisFun (Fin 4) ℝ (alpha k.succ)) j
          (EuclideanSpace.basisFun (Fin 4) ℝ o))

theorem actual_original_native_first_jet_full_raw_cover_identity
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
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
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
        (hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
        actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) (p+1)
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hTs 1) z.val =
          actualOriginalCoverFirstJetTensor S hGeom s p B
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) z.val := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hrow⟩ := actual_raw_general_tensor_first_cover_jet_equation S hGeom s hP
  refine ⟨B,hB,?_⟩
  intro p T hTs hT z
  let C := S.atlas.charts s
  let theta := originalOrbifoldTensorLift S.bundle C p T hT
  let W := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hTs 1
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hthetaSmooth : ContDiffAt ℝ ∞ theta z.val :=
    ((original_orbifold_tensor_lift_smooth S.bundle C p T hT z.val z.property.1).contDiffAt
      ((ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart).mem_nhds z.property.1))
  have htheta : DifferentiableAt ℝ theta z.val := hthetaSmooth.differentiableAt (by simp)
  rw [← full_cover_tensor_reconstruct_exact (p+1)
    (actualOriginalNativeTensorRawCoverRead S.bundle C (p+1) W z.val)]
  change fullCoverTensorReconstruct (p+1) _ = fullCoverTensorReconstruct (p+1) _
  apply congrArg (fullCoverTensorReconstruct (F := ASDAdjoint.AdjointModel) (p+1))
  funext alpha
  have hd : fderiv ℝ (fun x => theta x (fun j => e (alpha j.succ))) z.val (e (alpha 0)) =
      (fderiv ℝ theta z.val (e (alpha 0))) (fun j => e (alpha j.succ)) := by
    exact full_cover_tensor_fixed_evaluation_fderiv p theta z.val
      (fun j => e (alpha j.succ)) (e (alpha 0)) htheta
  have hargs : Fin.cons (ASDAdjoint.coverTangent nu C.chart z (e (alpha 0)))
      (fun j : Fin p => ASDAdjoint.coverTangent nu C.chart z (e (alpha j.succ))) =
      (fun j => ASDAdjoint.coverTangent nu C.chart z (e (alpha j))) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [actual_original_native_tensor_raw_cover_read_apply]
  have hWval : W (ASDAdjoint.coverPoint nu C.chart z)
      (fun j => ASDAdjoint.coverTangent nu C.chart z (e (alpha j))) =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1
        (ASDAdjoint.coverPoint nu C.chart z) (fun j => ASDAdjoint.coverTangent nu C.chart z (e (alpha j))) :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hTs 1
        (ASDAdjoint.coverPoint nu C.chart z)) _
  have hNargs := congrArg (fun args => C.fiberIsometry z
    (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1
      (ASDAdjoint.coverPoint nu C.chart z) args)) hargs
  have he := hrow p T hTs hT z (fun j => alpha j.succ) (alpha 0)
  dsimp only [theta,C,e] at hd
  rw [hd] at he
  exact (congrArg (C.fiberIsometry z) hWval).trans (hNargs.symm.trans he.symm)

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_FIRST_JET_EXACT_FULL_RAW_COVER_IDENTITY_END"
#print axioms actual_original_native_first_jet_full_raw_cover_identity

end ActualNativeFirstJetRawCoverIdentity


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem actual_original_cover_first_jet_tensor_compact_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀
      (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
      (z : Model 4), z ∈ L →
      ‖actualOriginalCoverFirstJetTensor S hGeom s p B theta z‖ ≤
        M * ((∑ i : Fin 4, ‖fderiv ℝ theta z (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) + ‖theta z‖) := by
  obtain ⟨A,hA⟩ := hL.exists_bound_of_continuousOn (hB.continuousOn.mono hLU)
  obtain ⟨C,hC,hGamma⟩ := actual_cover_christoffel_uniform_compact_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s) L hL
  obtain ⟨R,hR,hReconstruct⟩ := full_cover_tensor_reconstruct_uniform_norm_bound
    (F := ASDAdjoint.AdjointModel) (p+1)
  let A0 := max 1 A
  let C0 := A0 + (p : ℝ)*4*C
  let M := R * C0
  have hA0 : 1 ≤ A0 := le_max_left _ _
  have hpC : 0 ≤ (p : ℝ)*4*C :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (by norm_num)) (le_trans zero_le_one hC)
  have hC0 : 1 ≤ C0 := by dsimp only [C0]; linarith
  have hC0_nonneg : 0 ≤ C0 := le_trans zero_le_one hC0
  have hM : 1 ≤ M := by
    show 1 ≤ R*C0
    simpa only [one_mul] using mul_le_mul hR hC0 zero_le_one (le_trans zero_le_one hR)
  refine ⟨M,hM,?_⟩
  intro theta z hz
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let D := ∑ i : Fin 4, ‖fderiv ℝ theta z (e i)‖
  let V := ‖theta z‖
  let Gamma : Fin 4 → Fin 4 → Fin 4 → ℝ := fun o i j => CovariantSobolev.christoffel
    (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      (hGeom.metric.2.1.2.1 s)) (0 : Model 4) z o i j
  let components : (Fin (p+1) → Fin 4) → ASDAdjoint.AdjointModel := fun alpha =>
    (fderiv ℝ theta z (e (alpha 0))) (fun j => e (alpha j.succ)) +
      B z (e (alpha 0)) (theta z (fun j => e (alpha j.succ))) -
      ∑ j : Fin p, ∑ o : Fin 4, Gamma o (alpha 0) (alpha j.succ) •
        theta z (Function.update (fun k => e (alpha k.succ)) j (e o))
  have hV : 0 ≤ V := (theta z).opNorm_nonneg
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => (fderiv ℝ theta z (e i)).opNorm_nonneg
  have hcoord (v : Fin p → Model 4) (hv : ∀ j, ‖v j‖ ≤ 1) : ‖theta z v‖ ≤ V := by
    simpa only [Finset.prod_const_one,mul_one] using (theta z).le_opNorm_mul_prod_of_le hv
  have hcomponents (alpha : Fin (p+1) → Fin 4) : ‖components alpha‖ ≤ D + C0*V := by
    let v : Fin p → Model 4 := fun j => e (alpha j.succ)
    have hv : ∀ j, ‖v j‖ ≤ 1 := fun _ => by simp only [v,e,OrthonormalBasis.norm_eq_one,le_refl]
    have hderiv : ‖(fderiv ℝ theta z (e (alpha 0))) v‖ ≤ D := by
      calc
        _ ≤ ‖fderiv ℝ theta z (e (alpha 0))‖ := by
          simpa only [Finset.prod_const_one,mul_one] using
            (fderiv ℝ theta z (e (alpha 0))).le_opNorm_mul_prod_of_le hv
        _ ≤ D := Finset.single_le_sum
          (f := fun i : Fin 4 => ‖fderiv ℝ theta z (e i)‖)
          (fun i _ => (fderiv ℝ theta z (e i)).opNorm_nonneg) (Finset.mem_univ (alpha 0))
    have hconn : ‖B z (e (alpha 0)) (theta z v)‖ ≤ A0*V := by
      calc
        _ ≤ ‖B z (e (alpha 0))‖ * ‖theta z v‖ := (B z (e (alpha 0))).le_opNorm _
        _ ≤ (‖B z‖ * ‖e (alpha 0)‖) * ‖theta z v‖ :=
          mul_le_mul_of_nonneg_right ((B z).le_opNorm _) (norm_nonneg _)
        _ = ‖B z‖ * ‖theta z v‖ := by simp only [e,OrthonormalBasis.norm_eq_one,mul_one]
        _ ≤ A0*V := mul_le_mul ((hA z hz).trans (le_max_right _ _)) (hcoord v hv)
          (norm_nonneg _) (le_trans zero_le_one hA0)
    have hterm (j : Fin p) (o : Fin 4) :
        ‖Gamma o (alpha 0) (alpha j.succ) • theta z (Function.update v j (e o))‖ ≤ C*V := by
      rw [norm_smul]
      apply mul_le_mul (hGamma z hz o (alpha 0) (alpha j.succ))
        (hcoord _ (fun k => ?_)) (norm_nonneg _) (le_trans zero_le_one hC)
      by_cases hkj : k = j <;> simp [hkj,v,e]
    have hcorrection : ‖∑ j : Fin p, ∑ o : Fin 4,
        Gamma o (alpha 0) (alpha j.succ) • theta z (Function.update v j (e o))‖ ≤ (p:ℝ)*4*C*V := by
      calc
        _ ≤ ∑ j : Fin p, ‖∑ o : Fin 4,
            Gamma o (alpha 0) (alpha j.succ) • theta z (Function.update v j (e o))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin p, ∑ o : Fin 4,
            ‖Gamma o (alpha 0) (alpha j.succ) • theta z (Function.update v j (e o))‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ _j : Fin p, ∑ _o : Fin 4, C*V :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun o _ => hterm j o
        _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
    calc
      _ ≤ ‖(fderiv ℝ theta z (e (alpha 0))) v + B z (e (alpha 0)) (theta z v)‖ +
          ‖∑ j : Fin p, ∑ o : Fin 4, Gamma o (alpha 0) (alpha j.succ) • theta z (Function.update v j (e o))‖ :=
        norm_sub_le _ _
      _ ≤ (‖(fderiv ℝ theta z (e (alpha 0))) v‖ + ‖B z (e (alpha 0)) (theta z v)‖) +
          ‖∑ j : Fin p, ∑ o : Fin 4, Gamma o (alpha 0) (alpha j.succ) • theta z (Function.update v j (e o))‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (D + A0*V) + (p:ℝ)*4*C*V := add_le_add (add_le_add hderiv hconn) hcorrection
      _ = D + C0*V := by dsimp only [C0]; ring
  have htotal_nonneg : 0 ≤ D+C0*V := add_nonneg hD (mul_nonneg hC0_nonneg hV)
  have harray : ‖components‖ ≤ D+C0*V :=
    (pi_norm_le_iff_of_nonneg (x := components) htotal_nonneg).mpr hcomponents
  calc
    _ ≤ R * ‖components‖ := hReconstruct components
    _ ≤ R * (D+C0*V) := mul_le_mul_of_nonneg_left harray (le_trans zero_le_one hR)
    _ ≤ R * (C0*D+C0*V) := mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left hD hC0) le_rfl) (le_trans zero_le_one hR)
    _ = M*(D+V) := by dsimp only [M]; ring

run_cmd recordBoundary "ACTUAL_FULL_COVER_FIRST_JET_UNIFORM_COMPACT_REVERSE_H1_NORM_BOUND_END"
#print axioms actual_original_cover_first_jet_tensor_compact_bound


section ActualNativeFirstJetReverseH1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

theorem actual_original_native_first_jet_norm_compact_H1_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (p : ℕ) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (_hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T 1 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)‖ ≤
        M * ((∑ i : Fin 4, ‖fderiv ℝ (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT)
          z.val (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) +
          ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val‖) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hfull⟩ := actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  obtain ⟨R,hR,hmodel⟩ := actual_original_cover_first_jet_tensor_compact_bound S hGeom s p B hB.1 L hL hLU
  obtain ⟨C,hC,hraw⟩ := actual_native_tensor_HS_le_actual_raw_cover_read_on_compact S hGeom s L hL
  have hCpow : 0 ≤ C ^ (p+1) := pow_nonneg (le_trans zero_le_one hC) _
  refine ⟨C ^ (p+1)*R,?_,?_⟩
  · exact (by simpa only [one_mul] using
      mul_le_mul (one_le_pow₀ hC) hR zero_le_one hCpow)
  intro T hTs hT z hz
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let W := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hTs 1
  have hread : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T 1 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (W q) := by
    simpa only [one_smul] using LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) T 1 q (W q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hTs 1 q).symm
  rw [hread]
  calc
    _ ≤ C ^ (p+1) * ‖actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) (p+1) W z.val‖ :=
      hraw (p+1) ASDDomains.coefficientDimension ASDDomains.coefficientBasis W z hz
    _ = C ^ (p+1) * ‖actualOriginalCoverFirstJetTensor S hGeom s p B
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) z.val‖ := by rw [hfull p T hTs hT z]
    _ ≤ C ^ (p+1) * (R * ((∑ i : Fin 4, ‖fderiv ℝ
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) z.val
          (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) +
        ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val‖)) :=
      mul_le_mul_of_nonneg_left (hmodel _ z.val hz) hCpow
    _ = _ := by ring

theorem actual_original_descended_tensor_selected_lift_eq_on_source
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hdeck : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v))
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
      (actualOriginalCoverTensorDescend S hGeom s p theta)) :
    Set.EqOn (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
      (actualOriginalCoverTensorDescend S hGeom s p theta) hT) theta
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply actual_orbifold_tensor_lift_unique S.bundle (S.atlas.charts s) p
    (actualOriginalCoverTensorDescend S hGeom s p theta)
    (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p _ hT).continuousOn
    hsmooth.continuousOn
  · exact original_orbifold_tensor_lift_value S.bundle (S.atlas.charts s) p _ hT
  · intro z v
    exact (actual_original_descended_tensor_cover_read S hGeom s p theta hdeck z v).symm

theorem actual_original_descended_tensor_selected_lift_fderiv_eq
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hdeck : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v))
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
      (actualOriginalCoverTensorDescend S hGeom s p theta)) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    fderiv ℝ (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
      (actualOriginalCoverTensorDescend S hGeom s p theta) hT) z = fderiv ℝ theta z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).mem_nhds hz]
    with w hw
  exact actual_original_descended_tensor_selected_lift_eq_on_source S hGeom s p theta hsmooth hdeck hT hw

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_FIRST_JET_COMPACT_REVERSE_H1_AND_SAME_SELECTED_LIFT_END"
#print axioms actual_original_native_first_jet_norm_compact_H1_bound
#print axioms actual_original_descended_tensor_selected_lift_eq_on_source
#print axioms actual_original_descended_tensor_selected_lift_fderiv_eq

end ActualNativeFirstJetReverseH1


section ActualFullCoverFirstJetLp

set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_cover_first_jet_tensor_contDiffOn
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ContDiffOn ℝ ∞ theta (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    ContDiffOn ℝ ∞ (actualOriginalCoverFirstJetTensor S hGeom s p B theta)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have heval (v : Fin p → Model 4) : ContDiffOn ℝ ∞ (fun z => theta z v) U := by
    simpa only [actualFixedTensorEvaluation,ContinuousMultilinearMap.apply_apply,Function.comp_def] using
      (actualFixedTensorEvaluation p v).contDiff.comp_contDiffOn htheta
  have hdeval (i : Fin 4) (v : Fin p → Model 4) :
      ContDiffOn ℝ ∞ (fun z => (fderiv ℝ theta z (e i)) v) U := by
    have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ theta z (e i)) U :=
      (htheta.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    simpa only [actualFixedTensorEvaluation,ContinuousMultilinearMap.apply_apply,Function.comp_def] using
      (actualFixedTensorEvaluation p v).contDiff.comp_contDiffOn hd
  have hbe (i : Fin 4) : ContDiffOn ℝ ∞ (fun z => B z (e i)) U := hB.clm_apply contDiffOn_const
  unfold actualOriginalCoverFirstJetTensor
  apply (fullCoverTensorReconstruct (F := ASDAdjoint.AdjointModel) (p+1)).contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro alpha
  refine ((hdeval (alpha 0) (fun j => e (alpha j.succ))).add
    ((hbe (alpha 0)).clm_apply
      (heval (fun j => e (alpha j.succ))))).sub ?_
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro o _
  exact (actual_cover_smooth_metric_christoffel_smooth nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s) o (alpha 0) (alpha j.succ)).contDiffOn.smul
      (heval (Function.update (fun k => e (alpha k.succ)) j (e o)))

run_cmd recordBoundary "ACTUAL_FULL_COVER_FIRST_JET_RECONSTRUCTION_SMOOTH_ON_ORIGINAL_FULL_SOURCE_END"
#print axioms actual_original_cover_first_jet_tensor_contDiffOn

theorem actual_original_cover_first_jet_tensor_memLp_on_compact
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (mu : Measure (Model 4))
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ContDiffOn ℝ ∞ theta (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hv : MemLp theta 2 (mu.restrict L))
    (hd : ∀ i : Fin 4, MemLp (fun z => fderiv ℝ theta z (EuclideanSpace.basisFun (Fin 4) ℝ i))
      2 (mu.restrict L)) :
    MemLp (actualOriginalCoverFirstJetTensor S hGeom s p B theta) 2 (mu.restrict L) := by
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  obtain ⟨M,_,hbound⟩ := actual_original_cover_first_jet_tensor_compact_bound S hGeom s p B hB L hL hLU
  have hcont : ContinuousOn (actualOriginalCoverFirstJetTensor S hGeom s p B theta) L :=
    (actual_original_cover_first_jet_tensor_contDiffOn S hGeom s p B hB theta htheta).continuousOn.mono hLU
  have hc : AEStronglyMeasurable (actualOriginalCoverFirstJetTensor S hGeom s p B theta)
      (mu.restrict L) := hcont.aestronglyMeasurable hL.isClosed.measurableSet
  have hsum : MemLp (fun z => ∑ i : Fin 4,
      ‖fderiv ℝ theta z (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) 2 (mu.restrict L) :=
    memLp_finsetSum Finset.univ (fun i _ => (hd i).norm)
  apply ((hsum.add hv.norm).const_mul M).mono' hc
  filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
  exact hbound theta z hz

run_cmd recordBoundary "ACTUAL_FULL_COVER_FIRST_JET_L2_FROM_ORIGINAL_VALUE_AND_FOUR_DERIVATIVES_END"
#print axioms actual_original_cover_first_jet_tensor_memLp_on_compact

end ActualFullCoverFirstJetLp



end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
