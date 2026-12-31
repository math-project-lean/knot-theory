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

section OriginalActualTimeTransportPhysicalNorms
open PhysicalTangentMetric
open PhysicalTangentMetric.PhysicalTangent CFCMetricReadout

theorem original_actual_adjoint_end_coefficient_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (T : ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p hp)),
      ‖originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side p hp) T‖ = ‖T‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp T
  obtain ⟨V,hV⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E side p hp
  exact (congrArg norm (hV T)).trans (V.norm_map T)

set_option maxHeartbeats 1400000 in
/-- This uses the existing original PhysicalTangent carrier and norm. An
actual native metric isometry induces its literal physical linear isometry. -/
theorem original_native_metric_isometry_has_same_physical_tangent_isometry
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (g : ASDGeometry.Metric G) (q0 q1 : ASDGeometry.Complement G)
      (L : TangentSpace (𝓡 4) q0 →L[ℝ] TangentSpace (𝓡 4) q1),
      (∀ u v, g.tensor q0 u v = g.tensor q1 (L u) (L v)) →
      ∃ e : PhysicalTangent g q0 ≃ₗᵢ[ℝ] PhysicalTangent g q1,
        ∀ x, (e x).val = L x.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g q0 q1 L hL
  obtain ⟨a,ha⟩ := original_native_metric_isometry_invertible g g q0 q1 L hL
  let e := (toNativeCL g q0).trans (a.trans (toNativeCL g q1).symm)
  have hvalue (x : PhysicalTangent g q0) : (e x).val = L x.val :=
    congrArg (fun A => A x.val) ha
  refine ⟨{ e.toLinearEquiv with norm_map' := ?_ },hvalue⟩
  intro x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖e x‖ ^ 2 = g.tensor q1 (e x).val (e x).val := norm_sq_eq_g g q1 (e x)
    _ = g.tensor q0 x.val x.val := by rw [hvalue]; exact (hL x.val x.val).symm
    _ = ‖x‖ ^ 2 := (norm_sq_eq_g g q0 x).symm

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem original_actual_CFC_tensor_norm_invariant_under_native_isometry
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (q0 q1 : ASDGeometry.Complement G)
      (L : TangentSpace (𝓡 4) q0 →L[ℝ] TangentSpace (𝓡 4) q1),
      (∀ u v, g.tensor q0 u v = g.tensor q1 (L u) (L v)) →
    ∀ {p r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T0 : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q0) (ASDAdjoint.Fiber E q0))
      (T1 : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q1) (ASDAdjoint.Fiber E q1)),
      (∀ v, ‖T1 (fun i => L (v i))‖ = ‖T0 v‖) →
      ‖originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q1 b T1‖ =
        ‖originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q0 b T0‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g q0 q1 L hL p r b T0 T1 hT
  obtain ⟨e,he⟩ := original_native_metric_isometry_has_same_physical_tangent_isometry G g q0 q1 L hL
  let B0 := originalMetricONB g q0
  let B1 := B0.map e
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [originalTensorReadout_norm_sq ASDAdjoint.AdjointModel g q1 b B1 T1,
    originalTensorReadout_norm_sq ASDAdjoint.AdjointModel g q0 b B0 T0]
  apply Finset.sum_congr rfl
  intro alpha halpha
  simp only [physicalTensor_apply]
  have hvec : (fun j => (B1 (alpha j)).val) = (fun j => L (B0 (alpha j)).val) := by
    funext j
    simp only [B1,OrthonormalBasis.map_apply]
    exact he (B0 (alpha j))
  rw [hvec]
  exact congrArg (fun x : ℝ => x ^ 2) (hT (fun j => (B0 (alpha j)).val))

#print axioms original_actual_CFC_tensor_norm_invariant_under_native_isometry
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_PHYSICAL_TANGENT_NORM_AND_CFC_ALL_RANK_TENSOR_NORM_ARE_PRESERVED_BY_ACTUAL_NATIVE_METRIC_ISOMETRY_NO_NEW_NORM_OR_FRAME_ASSUMPTION_NOT_MEASURE_OR_CORE_L2_TRANSPORT_NOT_PASS"
end OriginalActualTimeTransportPhysicalNorms

section OriginalActualEndCFCNormTransport
open CFCMetricReadout

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
theorem original_actual_end_CFC_tensor_norm_eq_of_coefficient_transport
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (side : Bool)
      (z0 z1 : UnitS3 × Completion.PositiveTime)
      (hz0 : ASDGeometry.openEndMap (d := disk) side z0 ∉ Set.range (Completion.surfaceMap disk))
      (hz1 : ASDGeometry.openEndMap (d := disk) side z1 ∉ Set.range (Completion.surfaceMap disk))
      (L : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side z0 hz0) →L[ℝ]
        TangentSpace (𝓡 4) (ASDGeometry.endPoint G side z1 hz1)),
      (∀ u v, g.tensor (ASDGeometry.endPoint G side z0 hz0) u v =
        g.tensor (ASDGeometry.endPoint G side z1 hz1) (L u) (L v)) →
    ∀ {p r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T0 : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => TangentSpace (𝓡 4) (ASDGeometry.endPoint G side z0 hz0))
          (ASDAdjoint.Fiber E (ASDGeometry.endPoint G side z0 hz0)))
      (T1 : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => TangentSpace (𝓡 4) (ASDGeometry.endPoint G side z1 hz1))
          (ASDAdjoint.Fiber E (ASDGeometry.endPoint G side z1 hz1))),
      (∀ v, originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side z1 hz1)
        (T1 (fun i => L (v i))) =
        originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side z0 hz0) (T0 v)) →
      ‖originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g
        (ASDGeometry.endPoint G side z1 hz1) b T1‖ =
      ‖originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g
        (ASDGeometry.endPoint G side z0 hz0) b T0‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g side z0 z1 hz0 hz1 L hL p r b T0 T1 hT
  apply original_actual_CFC_tensor_norm_invariant_under_native_isometry E J g _ _ L hL b T0 T1
  intro v
  exact (original_actual_adjoint_end_coefficient_norm E side z1 hz1 _).symm.trans
    ((congrArg norm (hT v)).trans (original_actual_adjoint_end_coefficient_norm E side z0 hz0 _))

#print axioms original_actual_end_CFC_tensor_norm_eq_of_coefficient_transport
run_cmd Lean.logInfo "AGY30:LITERAL_ORIGINAL_END_COEFFICIENT_TRANSPORT_AND_SAME_METRIC_IMPLY_EXACT_ALL_RANK_CFC_TENSOR_NORM_TRANSPORT_NOT_ONLY_MODEL_COORDINATE_NORM_NOT_MEASURE_OR_CORE_L2_TRANSPORT_NOT_PASS"
end OriginalActualEndCFCNormTransport

section SameOriginalRawActualJetNormTransport

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2600000 in
/-- The already proved original jet value transport yields equality of the
literal original unweighted CFC jet norms, in every finite order. -/
theorem same_original_raw_native_jet_value_transport_preserves_actual_CFC_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)),
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (f : ASDGeometry.Complement S.completion → ASDGeometry.Complement S.completion),
      Set.MapsTo f region region →
      (∀ q ∈ region, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ {p : ℕ} (T0 T1 : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0)
      (hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1)
      (q : ASDGeometry.Complement S.completion), q ∈ region →
    ∀ k : ℕ,
      (∀ v : Fin (CovariantSobolev.tensorRank p k) → TangentSpace (𝓡 4) q,
        originalActualAdjointEndCoefficient S.bundle side (f q)
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T1 k (f q)
            (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) =
        originalActualAdjointEndCoefficient S.bundle side q
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T0 k q v)) →
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T1 k (f q)‖ =
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T0 k q‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro side region hread f hmap hmetric p T0 T1 hT0 hT1 q hq k hJet
  have hnorm (y : ASDGeometry.Complement S.completion) (hy : y ∈ region)
      (t : ASDAdjoint.Fiber S.bundle y) :
      ‖originalActualAdjointEndCoefficient S.bundle side y t‖ = ‖t‖ := by
    obtain ⟨z,hz,htz,hzy⟩ := (hread y).mp hy
    subst y
    exact original_actual_adjoint_end_coefficient_norm S.bundle side z hz t
  rw [← original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T1 hT1 k,
    ← original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T0 hT0 k]
  apply original_actual_CFC_tensor_norm_invariant_under_native_isometry S.bundle S.adjoint
    S.metricData.metric q (f q) (mfderiv (𝓡 4) (𝓡 4) f q) (hmetric q hq)
    ASDDomains.coefficientBasis
  intro v
  have hzero := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T0 hT0 k q) v
  have hone := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T1 hT1 k (f q))
      (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))
  have hcoef := (congrArg (originalActualAdjointEndCoefficient S.bundle side (f q)) hone).trans
    ((hJet v).trans (congrArg (originalActualAdjointEndCoefficient S.bundle side q) hzero.symm))
  exact (hnorm (f q) (hmap hq) _).symm.trans ((congrArg norm hcoef).trans (hnorm q hq _))

#print axioms same_original_raw_native_jet_value_transport_preserves_actual_CFC_jet_norm
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_EVERY_FINITE_JET_TRANSPORT_PRESERVES_LITERAL_ORIGINAL_UNWEIGHTED_CFC_WEIGHTEDJET_NORM_WITH_ACTUAL_METRIC_AND_NORMALIZED_ADJOINT_NORM_NOT_MEASURE_OR_CORE_L2_TRANSPORT_NOT_PASS"
end SameOriginalRawActualJetNormTransport

section OriginalActualNativeTimeMetricVolumePieces

set_option maxHeartbeats 1400000 in
theorem original_native_isometry_preserves_smooth_chart_metric_gram
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (g : ASDGeometry.Metric G)
      (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        g.tensor q u v = g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u)
          (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)),
      ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source →
    ∀ z ∈ (e.trans f).source,
      originalModelMapMetricGram g (e.trans f) z = originalModelMapMetricGram g e z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g f hf hmetric e he z hz
  have hfs := (hf (e z) hz.2).contMDiffAt (f.open_source.mem_nhds hz.2)
  have hes := (he z hz.1).contMDiffAt (e.open_source.mem_nhds hz.1)
  have hd := mfderiv_comp z (hfs.mdifferentiableAt (by simp)) (hes.mdifferentiableAt (by simp))
  change originalModelMapMetricGram g (f ∘ e) z = originalModelMapMetricGram g e z
  ext i j
  unfold originalModelMapMetricGram
  rw [hd]
  exact (hmetric (e z) hz.2 _ _).symm

set_option maxHeartbeats 1400000 in
theorem original_native_partial_homeomorphism_pullback_measure_on_borel_piece
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G))
      (μ : ASDGeometry.VolumeMeasure G) (A : Set (ASDGeometry.Complement G)),
      MeasurableSet A → A ⊆ f.source →
      Measure.map f.symm (μ.restrict f.target) A = μ (f '' A) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro f μ A hA hsub
  have himage : MeasurableSet (f '' A) := original_partial_equiv_measurable_image f.toPartialEquiv
    f.open_target f.continuousOn_symm A hA hsub
  have htarget : f '' A ⊆ f.target := by
    rintro y ⟨z,hz,rfl⟩
    exact f.map_source (hsub hz)
  have hm : AEMeasurable f.symm (μ.restrict f.target) :=
    f.continuousOn_symm.aemeasurable f.open_target.measurableSet
  have hae : f.symm ⁻¹' A =ᵐ[μ.restrict f.target] f '' A := by
    filter_upwards [ae_restrict_mem f.open_target.measurableSet] with q hq
    apply propext
    constructor
    · intro hqa
      exact ⟨f.symm q,hqa,f.right_inv hq⟩
    · rintro ⟨z,hz,heq⟩
      change f.symm q ∈ A
      rw [← heq,f.left_inv (hsub hz)]
      exact hz
  rw [Measure.map_apply_of_aemeasurable hm hA,measure_congr hae,
    Measure.restrict_apply himage,Set.inter_eq_left.mpr htarget]

#print axioms original_native_isometry_preserves_smooth_chart_metric_gram
#print axioms original_native_partial_homeomorphism_pullback_measure_on_borel_piece
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_METRIC_ISOMETRY_PRESERVES_LITERAL_SMOOTH_CHART_GRAM_AND_NATIVE_PARTIAL_HOMEOMORPHISM_HAS_EXACT_BOREL_PIECE_PULLBACK_MEASURE_LAW_NOT_GLOBAL_VOLUME_OR_CORE_L2_TRANSPORT_NOT_PASS"
end OriginalActualNativeTimeMetricVolumePieces

section OriginalActualNativeIsometryMetricVolumeChartPieces

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
theorem original_native_isometry_preserves_metric_volume_on_smooth_chart_piece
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
    ∀ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)),
      ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source →
    ∀ (B : Set (Model 4)), MeasurableSet B → B ⊆ (e.trans f).source →
      μ (f '' (e '' B)) = μ (e '' B) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ hμ f hf hmetric e he B hB hBsub
  have hcomp : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ (e.trans f) (e.trans f).source := by
    change ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ (f ∘ e) (e.source ∩ e ⁻¹' f.source)
    exact hf.comp (he.mono inter_subset_left) (fun z hz => hz.2)
  have hleft := original_metric_volume_smooth_chart_borel_image G g μ hμ (e.trans f) hcomp B hB hBsub
  have hright := original_metric_volume_smooth_chart_borel_image G g μ hμ e he B hB (fun z hz => (hBsub hz).1)
  have himage : (e.trans f) '' B = f '' (e '' B) := by rw [Set.image_image]; rfl
  rw [himage] at hleft
  apply hleft.trans
  apply Eq.trans _ hright.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hB] with z hz
  rw [original_native_isometry_preserves_smooth_chart_metric_gram G g f hf hmetric e he z (hBsub hz)]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
theorem original_native_isometry_preserves_metric_volume_on_native_chart_piece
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
    ∀ (a : ASDGeometry.Complement G) (A : Set (ASDGeometry.Complement G)),
      MeasurableSet A → A ⊆ (chartAt (Model 4) a).source → A ⊆ f.source →
      μ (f '' A) = μ A := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ f hf hmetric a A hA hAchart hAf
  let c := chartAt (Model 4) a
  let B := c '' A
  have hB : MeasurableSet B := original_partial_equiv_measurable_image c.toPartialEquiv
    c.open_target c.continuousOn_symm A hA hAchart
  have hBsub : B ⊆ (c.symm.trans f).source := by
    rintro z ⟨y,hy,rfl⟩
    refine ⟨c.map_source (hAchart hy),?_⟩
    change c.symm (c y) ∈ f.source
    rw [c.left_inv (hAchart hy)]
    exact hAf hy
  have hval : c.symm '' B = A := by
    ext y
    constructor
    · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
      rw [c.left_inv (hAchart hx)]
      exact hx
    · intro hy
      exact ⟨c y,⟨y,hy,rfl⟩,c.left_inv (hAchart hy)⟩
  have he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hvalue := original_native_isometry_preserves_metric_volume_on_smooth_chart_piece G g μ hμ f hf hmetric
    c.symm he B hB hBsub
  rw [hval] at hvalue
  exact hvalue

#print axioms original_native_isometry_preserves_metric_volume_on_native_chart_piece
run_cmd Lean.logInfo "AGY30:GENUINE_NATIVE_SMOOTH_ISOMETRY_PRESERVES_SAME_ORIGINAL_METRIC_VOLUME_ON_EVERY_BOREL_NATIVE_CHART_PIECE_BY_LITERAL_GRAM_DENSITY_NOT_YET_GLOBAL_VOLUME_OR_CORE_L2_TRANSPORT_NOT_PASS"
end OriginalActualNativeIsometryMetricVolumeChartPieces

section OriginalActualGlobalNativeIsometryMetricVolume

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2600000 in
theorem original_native_smooth_partial_isometry_preserves_metric_volume_of_borel_image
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
    ∀ (A : Set (ASDGeometry.Complement G)), MeasurableSet A → A ⊆ f.source →
      μ (f '' A) = μ A := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ f hf hmetric A hA hAsub
  let σ := Measure.map f.symm (μ.restrict f.target)
  let U := fun a : ASDGeometry.Complement G => f.source ∩ (chartAt (Model 4) a).source
  have hU (a : ASDGeometry.Complement G) : IsOpen (U a) :=
    f.open_source.inter (chartAt (Model 4) a).open_source
  have hcover : f.source ⊆ ⋃ a, U a := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨q,hq,mem_chart_source (Model 4) q⟩
  obtain ⟨I,hI,hIc⟩ := (HereditarilyLindelofSpace.isLindelof f.source).elim_countable_subcover U hU hcover
  have hUnion : (⋃ a ∈ I, U a) = f.source := by
    apply Set.Subset.antisymm _ hIc
    intro q hq
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hq
    obtain ⟨_,hqa⟩ := Set.mem_iUnion.mp ha
    exact hqa.1
  have hlocal (a : ASDGeometry.Complement G) : σ.restrict (U a) = μ.restrict (U a) := by
    ext B hB
    rw [Measure.restrict_apply hB,Measure.restrict_apply hB]
    have hBU : MeasurableSet (B ∩ U a) := hB.inter (hU a).measurableSet
    change Measure.map f.symm (μ.restrict f.target) (B ∩ U a) = μ (B ∩ U a)
    rw [original_native_partial_homeomorphism_pullback_measure_on_borel_piece G f μ (B ∩ U a)
      hBU (fun q hq => hq.2.1)]
    exact original_native_isometry_preserves_metric_volume_on_native_chart_piece G g μ hμ f hf hmetric a
      (B ∩ U a) hBU (fun q hq => hq.2.2) (fun q hq => hq.2.1)
  have hglobal : σ.restrict f.source = μ.restrict f.source := by
    rw [← hUnion]
    exact (Measure.restrict_biUnion_congr hI).mpr (fun a _ => hlocal a)
  have hvalue := congrArg (fun m : Measure (ASDGeometry.Complement G) => m A) hglobal
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,Set.inter_eq_left.mpr hAsub] at hvalue
  change Measure.map f.symm (μ.restrict f.target) A = μ A at hvalue
  rw [original_native_partial_homeomorphism_pullback_measure_on_borel_piece G f μ A hA hAsub] at hvalue
  exact hvalue

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2600000 in
/-- The actual smooth partial isometry preserves the SAME original metric
volume measure between its source and target, as a whole measure equality. -/
theorem original_native_smooth_partial_isometry_preserves_original_metric_volume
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
      Measure.map f (μ.restrict f.source) = μ.restrict f.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ f hf hmetric
  ext B hB
  let A := f.symm '' (B ∩ f.target)
  have hA : MeasurableSet A := original_partial_equiv_measurable_image f.symm.toPartialEquiv
    f.open_source f.continuousOn (B ∩ f.target) (hB.inter f.open_target.measurableSet) inter_subset_right
  have hAsub : A ⊆ f.source := by
    rintro q ⟨y,hy,rfl⟩
    exact f.map_target hy.2
  have himage : f '' A = B ∩ f.target := by
    ext y
    constructor
    · rintro ⟨q,⟨z,hz,rfl⟩,rfl⟩
      rw [f.right_inv hz.2]
      exact hz
    · intro hy
      exact ⟨f.symm y,⟨y,hy,rfl⟩,f.right_inv hy.2⟩
  have hae : f ⁻¹' B =ᵐ[μ.restrict f.source] A := by
    filter_upwards [ae_restrict_mem f.open_source.measurableSet] with q hq
    apply propext
    constructor
    · intro hBq
      exact ⟨f q,⟨hBq,f.map_source hq⟩,f.left_inv hq⟩
    · rintro ⟨y,hy,heq⟩
      change f q ∈ B
      rw [← heq,f.right_inv hy.2]
      exact hy.1
  have hm : AEMeasurable f (μ.restrict f.source) :=
    f.continuousOn.aemeasurable f.open_source.measurableSet
  rw [Measure.map_apply_of_aemeasurable hm hB,measure_congr hae,
    Measure.restrict_apply hA,Set.inter_eq_left.mpr hAsub,Measure.restrict_apply hB]
  have hv := original_native_smooth_partial_isometry_preserves_metric_volume_of_borel_image G g μ hμ f hf hmetric A hA hAsub
  rw [himage] at hv
  exact hv.symm

#print axioms original_native_smooth_partial_isometry_preserves_original_metric_volume
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_SMOOTH_PARTIAL_ISOMETRY_PRESERVES_WHOLE_SAME_ORIGINAL_METRIC_VOLUME_BETWEEN_SOURCE_AND_TARGET_BY_COUNTABLE_CHART_GLUE_NO_FREE_REFERENCE_MEASURE_NOT_FULL_AXIS_CORE_L2_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualGlobalNativeIsometryMetricVolume

section OriginalActualNativeTimeL2MeasureTransport

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
theorem original_native_smooth_partial_isometry_eLpNorm_comp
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
    ∀ {V : Type v} [NormedAddCommGroup V] (F : ASDGeometry.Complement G → V),
      AEStronglyMeasurable F (μ.restrict f.target) →
      eLpNorm (F ∘ f) 2 (μ.restrict f.source) = eLpNorm F 2 (μ.restrict f.target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ f hf hmetric V instV F hF
  have hm := original_native_smooth_partial_isometry_preserves_original_metric_volume G g μ hμ f hf hmetric
  have hfAE : AEMeasurable f (μ.restrict f.source) :=
    f.continuousOn.aemeasurable f.open_source.measurableSet
  have hFmap : AEStronglyMeasurable F (Measure.map f (μ.restrict f.source)) := by
    rw [hm]
    exact hF
  have hnorm := eLpNorm_map_measure (p := 2) hFmap hfAE
  rw [hm] at hnorm
  exact hnorm.symm

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
theorem same_original_raw_native_time_isometry_eLpNorm_comp_le_global
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ {V : Type v} [NormedAddCommGroup V] (F : ASDGeometry.Complement S.completion → V),
      AEStronglyMeasurable F S.measure →
      eLpNorm (F ∘ f) 2 (S.measure.restrict f.source) ≤ eLpNorm F 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro f hf hmetric V instV F hF
  rw [original_native_smooth_partial_isometry_eLpNorm_comp S.completion S.metricData.metric S.measure hS.volume
    f hf hmetric F (hF.mono_measure Measure.restrict_le_self)]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

#print axioms same_original_raw_native_time_isometry_eLpNorm_comp_le_global
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_MEASURE_HAS_EXACT_NATIVE_TIME_ISOMETRY_L2_COMPOSITION_TRANSPORT_AND_GLOBAL_L2_BOUND_NOT_ORBIFOLD_CORE_CUTOFF_PRODUCT_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualNativeTimeL2MeasureTransport

section OriginalOffAxisCoordinateFTC
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

def originalFourCoordinateOffAxis : Set (Fin 4 → ℝ) := {x | x 2 ≠ 0 ∨ x 3 ≠ 0}

theorem original_four_coordinate_off_axis_isOpen : IsOpen originalFourCoordinateOffAxis := by
  have h2 : IsOpen {x : Fin 4 → ℝ | x 2 ≠ 0} :=
    (isClosed_eq (continuous_apply 2) continuous_const).isOpen_compl
  have h3 : IsOpen {x : Fin 4 → ℝ | x 3 ≠ 0} :=
    (isClosed_eq (continuous_apply 3) continuous_const).isOpen_compl
  exact h2.union h3

theorem original_coordinate_derivative_smooth_off_normal_axis
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis) (i : Fin 4) :
    ContDiffOn ℝ ∞ (originalCoordinateDerivative i f) originalFourCoordinateOffAxis := by
  intro x hx
  have hAt := (hf x hx).contDiffAt (original_four_coordinate_off_axis_isOpen.mem_nhds hx)
  exact ((hAt.fderiv_right (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

set_option maxHeartbeats 1000000 in
/-- FTC on an actual coordinate line only requires smoothness along that
line. The same original compact support and directional derivative remain. -/
theorem original_coordinate_line_enorm_bound_off_normal_axis
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (i : Fin 4) (x : Fin 4 → ℝ)
    (hline : ∀ t : ℝ, Function.update x i t ∈ originalFourCoordinateOffAxis) :
    ‖f x‖ₑ ≤ ∫⁻ t : ℝ, ‖originalCoordinateDerivative i f (Function.update x i t)‖ₑ := by
  have hs : ContDiff ℝ 1 (fun t : ℝ => f (Function.update x i t)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hAt := (hf _ (hline t)).contDiffAt
      (original_four_coordinate_off_axis_isOpen.mem_nhds (hline t))
    exact (hAt.of_le (by simp)).comp t (contDiff_update 1 x i).contDiffAt
  have hcs : HasCompactSupport (fun t : ℝ => f (Function.update x i t)) :=
    hc.comp_isClosedEmbedding (isClosedEmbedding_update x i)
  have hd (t : ℝ) : deriv (fun s : ℝ => f (Function.update x i s)) t =
      originalCoordinateDerivative i f (Function.update x i t) := by
    have hAt := (hf _ (hline t)).contDiffAt
      (original_four_coordinate_off_axis_isOpen.mem_nhds (hline t))
    exact ((hAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_update x i t)).deriv
  have h := (HasCompactSupport.enorm_le_lintegral_Ici_deriv hs hcs (x i)).trans
    (lintegral_mono' Measure.restrict_le_self (le_refl _))
  simpa only [Function.update_eq_self,hd] using h

#print axioms original_coordinate_line_enorm_bound_off_normal_axis
run_cmd Lean.logInfo "AGY30:EXPLICIT_ORIGINAL_COORDINATE_LINE_FTC_EXTENDS_TO_FUNCTIONS_SMOOTH_ONLY_OFF_NORMAL_AXIS_WHEN_ACTUAL_LINE_AVOIDS_AXIS_WITH_SAME_SUPPORT_AND_DERIVATIVE_NOT_FOUR_COORDINATE_OR_UNIFORM_END_H4_NOT_PASS"
end OriginalOffAxisCoordinateFTC

section OriginalOffAxisFourCoordinateGridFTC
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1800000 in
/-- Four actual FTC steps remain valid with smoothness only off the normal
axis. At the last normal step the preceding normal coordinate is nonzero
almost everywhere in the same Lebesgue measure. -/
theorem original_four_coordinate_grid_enorm_bound_off_axis_of_third_ne_zero
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (x : Fin 4 → ℝ) (hx : x 3 ≠ 0) :
    ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ,
      ‖originalFourCoordinateMixedDerivative f ![t0,t1,t2,t3]‖ₑ := by
  let f0 := originalCoordinateDerivative 0 f
  let f1 := originalCoordinateDerivative 1 f0
  let f2 := originalCoordinateDerivative 2 f1
  have hs0 := original_coordinate_derivative_smooth_off_normal_axis hf 0
  have hs1 := original_coordinate_derivative_smooth_off_normal_axis hs0 1
  have hs2 := original_coordinate_derivative_smooth_off_normal_axis hs1 2
  have hc0 := original_coordinate_derivative_compact_support hc 0
  have hc1 := original_coordinate_derivative_compact_support hc0 1
  have hc2 := original_coordinate_derivative_compact_support hc1 2
  have hline (i : Fin 4) (hi : i ≠ 3) (y : Fin 4 → ℝ) (hy : y 3 ≠ 0) :
      ∀ t : ℝ, Function.update y i t ∈ originalFourCoordinateOffAxis := by
    intro t
    right
    simpa only [Function.update_of_ne hi.symm] using hy
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  calc
    ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ‖f0 (Function.update x 0 t0)‖ₑ :=
      original_coordinate_line_enorm_bound_off_normal_axis hf hc 0 x (hline 0 (by decide) x hx)
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ,
        ‖f1 (Function.update (Function.update x 0 t0) 1 t1)‖ₑ := by
      apply lintegral_mono
      intro t0
      apply original_coordinate_line_enorm_bound_off_normal_axis hs0 hc0 1
      apply hline 1 (by decide)
      simpa using hx
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ,
        ‖f2 (Function.update (Function.update (Function.update x 0 t0) 1 t1) 2 t2)‖ₑ := by
      apply lintegral_mono
      intro t0
      apply lintegral_mono
      intro t1
      apply original_coordinate_line_enorm_bound_off_normal_axis hs1 hc1 2
      apply hline 2 (by decide)
      simpa using hx
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ,
        ‖originalFourCoordinateMixedDerivative f ![t0,t1,t2,t3]‖ₑ := by
      apply lintegral_mono
      intro t0
      apply lintegral_mono
      intro t1
      apply lintegral_mono_ae
      filter_upwards [hne] with t2 ht2
      have hline3 : ∀ t3 : ℝ,
          Function.update (Function.update (Function.update (Function.update x 0 t0) 1 t1) 2 t2) 3 t3 ∈
            originalFourCoordinateOffAxis := by
        intro t3
        left
        simpa using ht2
      have h := original_coordinate_line_enorm_bound_off_normal_axis hs2 hc2 3
        (Function.update (Function.update (Function.update x 0 t0) 1 t1) 2 t2) hline3
      refine h.trans_eq (lintegral_congr fun t3 => ?_)
      congr 2
      funext i
      fin_cases i <;> simp

#print axioms original_four_coordinate_grid_enorm_bound_off_axis_of_third_ne_zero
run_cmd Lean.logInfo "AGY30:ACTUAL_COMPACT_OFF_AXIS_SMOOTH_FUNCTION_HAS_GENUINE_FOUR_COORDINATE_FTC_BOUND_USING_AE_NORMAL_LINE_WITH_SAME_LEBESGUE_MEASURE_NOT_ASSUMED_AXIS_EXTENSION_NOT_COMPLETE_NORMAL_CASES_OR_UNIFORM_END_H4_NOT_PASS"
end OriginalOffAxisFourCoordinateGridFTC

section OriginalOffAxisReverseNormalGridFTC
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

def originalFourCoordinateReverseNormalMixedDerivative (f : (Fin 4 → ℝ) → F) :
    (Fin 4 → ℝ) → F :=
  originalCoordinateDerivative 2 (originalCoordinateDerivative 3
    (originalCoordinateDerivative 1 (originalCoordinateDerivative 0 f)))

set_option maxHeartbeats 1800000 in
theorem original_four_coordinate_grid_enorm_bound_off_axis_of_second_ne_zero
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (x : Fin 4 → ℝ) (hx : x 2 ≠ 0) :
    ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t3 : ℝ, ∫⁻ t2 : ℝ,
      ‖originalFourCoordinateReverseNormalMixedDerivative f ![t0,t1,t2,t3]‖ₑ := by
  let f0 := originalCoordinateDerivative 0 f
  let f1 := originalCoordinateDerivative 1 f0
  let f2 := originalCoordinateDerivative 3 f1
  have hs0 := original_coordinate_derivative_smooth_off_normal_axis hf 0
  have hs1 := original_coordinate_derivative_smooth_off_normal_axis hs0 1
  have hs2 := original_coordinate_derivative_smooth_off_normal_axis hs1 3
  have hc0 := original_coordinate_derivative_compact_support hc 0
  have hc1 := original_coordinate_derivative_compact_support hc0 1
  have hc2 := original_coordinate_derivative_compact_support hc1 3
  have hline (i : Fin 4) (hi : i ≠ 2) (y : Fin 4 → ℝ) (hy : y 2 ≠ 0) :
      ∀ t : ℝ, Function.update y i t ∈ originalFourCoordinateOffAxis := by
    intro t
    left
    simpa only [Function.update_of_ne hi.symm] using hy
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  calc
    ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ‖f0 (Function.update x 0 t0)‖ₑ :=
      original_coordinate_line_enorm_bound_off_normal_axis hf hc 0 x (hline 0 (by decide) x hx)
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ,
        ‖f1 (Function.update (Function.update x 0 t0) 1 t1)‖ₑ := by
      apply lintegral_mono
      intro t0
      apply original_coordinate_line_enorm_bound_off_normal_axis hs0 hc0 1
      apply hline 1 (by decide)
      simpa using hx
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t3 : ℝ,
        ‖f2 (Function.update (Function.update (Function.update x 0 t0) 1 t1) 3 t3)‖ₑ := by
      apply lintegral_mono
      intro t0
      apply lintegral_mono
      intro t1
      apply original_coordinate_line_enorm_bound_off_normal_axis hs1 hc1 3
      apply hline 3 (by decide)
      simpa using hx
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t3 : ℝ, ∫⁻ t2 : ℝ,
        ‖originalFourCoordinateReverseNormalMixedDerivative f ![t0,t1,t2,t3]‖ₑ := by
      apply lintegral_mono
      intro t0
      apply lintegral_mono
      intro t1
      apply lintegral_mono_ae
      filter_upwards [hne] with t3 ht3
      have hline2 : ∀ t2 : ℝ,
          Function.update (Function.update (Function.update (Function.update x 0 t0) 1 t1) 3 t3) 2 t2 ∈
            originalFourCoordinateOffAxis := by
        intro t2
        right
        simpa using ht3
      have h := original_coordinate_line_enorm_bound_off_normal_axis hs2 hc2 2
        (Function.update (Function.update (Function.update x 0 t0) 1 t1) 3 t3) hline2
      refine h.trans_eq (lintegral_congr fun t2 => ?_)
      congr 2
      funext i
      fin_cases i <;> simp

#print axioms original_four_coordinate_grid_enorm_bound_off_axis_of_second_ne_zero
run_cmd Lean.logInfo "AGY30:BOTH_OFF_AXIS_NORMAL_CASES_HAVE_GENUINE_FOUR_COORDINATE_FTC_USING_ORDER0123_OR0132_AND_AE_LAST_NORMAL_LINE_NOT_AXIS_SMOOTHNESS_ASSUMPTION_NOT_YET_SINGLE_GLOBAL_L2_H4_BOUND_NOT_PASS"
end OriginalOffAxisReverseNormalGridFTC

section OriginalOffAxisSmoothFunctionGerms
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1400000 in
theorem original_off_axis_smooth_function_has_global_smooth_germ
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    ∃ G : (Fin 4 → ℝ) → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (original_four_coordinate_off_axis_isOpen.mem_nhds hx)
  let b : ContDiffBump x := {
    rIn := r/2
    rOut := r
    rIn_pos := half_pos hr
    rIn_lt_rOut := half_lt_self hr }
  have hbsub : tsupport b ⊆ originalFourCoordinateOffAxis := by
    rw [b.tsupport_eq]
    exact hrsub
  let G := fun y => b y • f y
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ originalFourCoordinateOffAxis
    · exact b.contDiffAt.smul
        ((hf y hy).contDiffAt (original_four_coordinate_off_axis_isOpen.mem_nhds hy))
    · have hyb : y ∉ tsupport b := fun h => hy (hbsub h)
      have hbzero : (b : (Fin 4 → ℝ) → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyb
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Fin 4 → ℝ => (0 : F)) y).congr_of_eventuallyEq
      filter_upwards [hbzero] with z hz
      change b z = (0 : ℝ) at hz
      change b z • f z = 0
      rw [hz,zero_smul]
  refine ⟨G,hG,?_⟩
  filter_upwards [b.eventuallyEq_one] with y hy
  change b y = (1 : ℝ) at hy
  change b y • f y = f y
  rw [hy,one_smul]

theorem original_coordinate_derivative_respects_germs
    {f g : (Fin 4 → ℝ) → F} {x : Fin 4 → ℝ} (h : f =ᶠ[𝓝 x] g) (i : Fin 4) :
    originalCoordinateDerivative i f =ᶠ[𝓝 x] originalCoordinateDerivative i g := by
  have hnear := h.eventually_nhds
  filter_upwards [hnear] with y hy
  have hy' : f =ᶠ[𝓝 y] g := hy
  exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] F => L (Pi.single i 1))
    (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hy')

#print axioms original_off_axis_smooth_function_has_global_smooth_germ
#print axioms original_coordinate_derivative_respects_germs
run_cmd Lean.logInfo "AGY30:ACTUAL_OFF_AXIS_SMOOTH_FUNCTION_HAS_GLOBAL_SMOOTH_IDENTICAL_GERM_AND_LITERAL_COORDINATE_DERIVATIVES_PRESERVE_GERMS_NOT_AXIS_EXTENSION_OR_END_UNIFORM_H4_NOT_PASS"
end OriginalOffAxisSmoothFunctionGerms

-- Owned unsubmitted fragment. Append only after the verified current baseline.
section OriginalOffAxisActualFourthDerivative
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1400000 in
theorem original_reverse_normal_mixed_derivative_is_actual_fourth_fderiv
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (x : Fin 4 → ℝ) :
    originalFourCoordinateReverseNormalMixedDerivative f x = iteratedFDeriv ℝ 4 f x
      ![Pi.single 2 1,Pi.single 3 1,Pi.single 1 1,Pi.single 0 1] := by
  have h0 : originalCoordinateDerivative 0 f =
      fun y => iteratedFDeriv ℝ 1 f y ![Pi.single 0 1] := by
    funext y
    exact (iteratedFDeriv_one_apply (f := f) (x := y) ![Pi.single 0 1]).symm
  have h1 : originalCoordinateDerivative 1 (originalCoordinateDerivative 0 f) =
      fun y => iteratedFDeriv ℝ 2 f y ![Pi.single 1 1,Pi.single 0 1] := by
    rw [h0]
    funext y
    exact original_coordinate_derivative_of_iterated_fderiv hf 1 ![Pi.single 0 1] 1 y
  have h2 : originalCoordinateDerivative 3 (originalCoordinateDerivative 1
      (originalCoordinateDerivative 0 f)) =
      fun y => iteratedFDeriv ℝ 3 f y ![Pi.single 3 1,Pi.single 1 1,Pi.single 0 1] := by
    rw [h1]
    funext y
    exact original_coordinate_derivative_of_iterated_fderiv hf 2 ![Pi.single 1 1,Pi.single 0 1] 3 y
  change originalCoordinateDerivative 2 _ x = _
  rw [h2]
  exact original_coordinate_derivative_of_iterated_fderiv hf 3
    ![Pi.single 3 1,Pi.single 1 1,Pi.single 0 1] 2 x

theorem original_reverse_normal_mixed_derivative_norm_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (x : Fin 4 → ℝ) :
    ‖originalFourCoordinateReverseNormalMixedDerivative f x‖ ≤ ‖iteratedFDeriv ℝ 4 f x‖ := by
  rw [original_reverse_normal_mixed_derivative_is_actual_fourth_fderiv hf]
  have h := (iteratedFDeriv ℝ 4 f x).le_opNorm
    ![Pi.single 2 1,Pi.single 3 1,Pi.single 1 1,Pi.single 0 1]
  simpa [Fin.prod_univ_succ,Pi.norm_single] using h

set_option maxHeartbeats 1800000 in
theorem original_off_axis_mixed_derivative_norm_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    ‖originalFourCoordinateMixedDerivative f x‖ ≤ ‖iteratedFDeriv ℝ 4 f x‖ := by
  obtain ⟨G,hG,hgerm⟩ := original_off_axis_smooth_function_has_global_smooth_germ hf x hx
  have hmix := original_coordinate_derivative_respects_germs
    (original_coordinate_derivative_respects_germs
      (original_coordinate_derivative_respects_germs
        (original_coordinate_derivative_respects_germs hgerm 0) 1) 2) 3
  change originalFourCoordinateMixedDerivative G =ᶠ[𝓝 x] originalFourCoordinateMixedDerivative f at hmix
  have hjet := (hgerm.iteratedFDeriv ℝ 4).eq_of_nhds
  calc
    ‖originalFourCoordinateMixedDerivative f x‖ = ‖originalFourCoordinateMixedDerivative G x‖ :=
      congrArg norm hmix.eq_of_nhds.symm
    _ ≤ ‖iteratedFDeriv ℝ 4 G x‖ := original_four_coordinate_mixed_derivative_norm_bound hG x
    _ = ‖iteratedFDeriv ℝ 4 f x‖ := congrArg norm hjet

set_option maxHeartbeats 1800000 in
theorem original_off_axis_reverse_normal_mixed_derivative_norm_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    ‖originalFourCoordinateReverseNormalMixedDerivative f x‖ ≤ ‖iteratedFDeriv ℝ 4 f x‖ := by
  obtain ⟨G,hG,hgerm⟩ := original_off_axis_smooth_function_has_global_smooth_germ hf x hx
  have hmix := original_coordinate_derivative_respects_germs
    (original_coordinate_derivative_respects_germs
      (original_coordinate_derivative_respects_germs
        (original_coordinate_derivative_respects_germs hgerm 0) 1) 3) 2
  change originalFourCoordinateReverseNormalMixedDerivative G =ᶠ[𝓝 x]
    originalFourCoordinateReverseNormalMixedDerivative f at hmix
  have hjet := (hgerm.iteratedFDeriv ℝ 4).eq_of_nhds
  calc
    ‖originalFourCoordinateReverseNormalMixedDerivative f x‖ =
        ‖originalFourCoordinateReverseNormalMixedDerivative G x‖ := congrArg norm hmix.eq_of_nhds.symm
    _ ≤ ‖iteratedFDeriv ℝ 4 G x‖ := original_reverse_normal_mixed_derivative_norm_bound hG x
    _ = ‖iteratedFDeriv ℝ 4 f x‖ := congrArg norm hjet

#print axioms original_off_axis_mixed_derivative_norm_bound
#print axioms original_off_axis_reverse_normal_mixed_derivative_norm_bound
run_cmd Lean.logInfo "AGY30:BOTH_LITERAL_OFF_AXIS_FTC_MIXED_DERIVATIVES_ARE_BOUNDED_BY_SAME_ACTUAL_ITERATED_FDERIV4_VIA_GENUINE_SMOOTH_GERMS_NOT_AXIS_EXTENSION_NOT_GLOBAL_H4_NOT_PASS"
end OriginalOffAxisActualFourthDerivative

section OriginalOffAxisMeasurableExtensions
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_four_coordinate_off_axis_ae :
    ∀ᵐ x : Fin 4 → ℝ ∂volume, x ∈ originalFourCoordinateOffAxis := by
  have h := Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) (3 : Fin 4) 0
  exact h.mono (fun x hx => Or.inr hx)

theorem original_off_axis_continuous_aestronglyMeasurable
    {f : (Fin 4 → ℝ) → F} (hf : ContinuousOn f originalFourCoordinateOffAxis) :
    AEStronglyMeasurable f volume := by
  have h := hf.aestronglyMeasurable (μ := (volume : Measure (Fin 4 → ℝ)))
    original_four_coordinate_off_axis_isOpen.measurableSet
  have hμ : (volume : Measure (Fin 4 → ℝ)).restrict originalFourCoordinateOffAxis = volume :=
    Measure.restrict_eq_self_of_ae_mem original_four_coordinate_off_axis_ae
  rwa [hμ] at h

theorem original_iterated_fderiv_smooth_off_axis
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis) (j : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j f) originalFourCoordinateOffAxis := by
  intro x hx
  have hAt := (hf x hx).contDiffAt (original_four_coordinate_off_axis_isOpen.mem_nhds hx)
  exact (hAt.iteratedFDeriv_right (i := j) (m := ∞) (by simp)).contDiffWithinAt

theorem original_off_axis_continuous_enorm_has_measurable_extension
    {f : (Fin 4 → ℝ) → F} (hf : ContinuousOn f originalFourCoordinateOffAxis) :
    ∃ g : (Fin 4 → ℝ) → ℝ≥0∞, Measurable g ∧
      ∀ x ∈ originalFourCoordinateOffAxis, g x = ‖f x‖ₑ := by
  have hm : Measurable (fun x : originalFourCoordinateOffAxis => ‖f x.val‖ₑ) :=
    hf.enorm.domRestrict.measurable
  obtain ⟨g,hg,hval⟩ := (MeasurableEmbedding.subtype_coe
    original_four_coordinate_off_axis_isOpen.measurableSet).exists_measurable_extend hm (fun _ => ⟨0⟩)
  refine ⟨g,hg,?_⟩
  intro x hx
  exact congrFun hval ⟨x,hx⟩

#print axioms original_off_axis_continuous_aestronglyMeasurable
#print axioms original_off_axis_continuous_enorm_has_measurable_extension
run_cmd Lean.logInfo "AGY30:ACTUAL_OFF_AXIS_CONTINUOUS_FUNCTIONS_AND_ITERATED_DERIVATIVES_HAVE_SAME_VOLUME_AE_STRONG_MEASURABILITY_AND_GENUINE_BOREL_ENORM_EXTENSION_NOT_AXIS_SMOOTH_EXTENSION_NOT_GLOBAL_H4_NOT_PASS"
end OriginalOffAxisMeasurableExtensions


section OriginalOffAxisFullVolumeIntegral
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1800000 in
theorem original_off_axis_point_bound_by_actual_fourth_derivative_integral
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    ‖f x‖ₑ ≤ ∫⁻ y : Fin 4 → ℝ, ‖iteratedFDeriv ℝ 4 f y‖ₑ := by
  obtain ⟨g,hg,hgval⟩ := original_off_axis_continuous_enorm_has_measurable_extension
    (original_iterated_fderiv_smooth_off_axis hf 4).continuousOn
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hvol : (∫⁻ y : Fin 4 → ℝ, g y) = ∫⁻ y : Fin 4 → ℝ, ‖iteratedFDeriv ℝ 4 f y‖ₑ :=
    lintegral_congr_ae (original_four_coordinate_off_axis_ae.mono fun y hy => hgval y hy)
  have hiter : (∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ, g ![t0,t1,t2,t3]) =
      ∫⁻ y : Fin 4 → ℝ, g y := by
    exact (original_pi_lintegral_is_iterated 4 g hg).symm
  by_cases hx3 : x 3 ≠ 0
  · calc
      ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ,
          ‖originalFourCoordinateMixedDerivative f ![t0,t1,t2,t3]‖ₑ :=
        original_four_coordinate_grid_enorm_bound_off_axis_of_third_ne_zero hf hc x hx3
      _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ, g ![t0,t1,t2,t3] := by
        apply lintegral_mono
        intro t0
        apply lintegral_mono
        intro t1
        apply lintegral_mono
        intro t2
        apply lintegral_mono_ae
        filter_upwards [hne] with t3 ht3
        have hy : (![t0,t1,t2,t3] : Fin 4 → ℝ) ∈ originalFourCoordinateOffAxis := Or.inr ht3
        rw [hgval _ hy]
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
          (original_off_axis_mixed_derivative_norm_bound hf _ hy)
      _ = ∫⁻ y : Fin 4 → ℝ, g y := hiter
      _ = ∫⁻ y : Fin 4 → ℝ, ‖iteratedFDeriv ℝ 4 f y‖ₑ := hvol
  · have hx2 : x 2 ≠ 0 := hx.resolve_right hx3
    calc
      ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t3 : ℝ, ∫⁻ t2 : ℝ,
          ‖originalFourCoordinateReverseNormalMixedDerivative f ![t0,t1,t2,t3]‖ₑ :=
        original_four_coordinate_grid_enorm_bound_off_axis_of_second_ne_zero hf hc x hx2
      _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t3 : ℝ, ∫⁻ t2 : ℝ, g ![t0,t1,t2,t3] := by
        apply lintegral_mono
        intro t0
        apply lintegral_mono
        intro t1
        apply lintegral_mono
        intro t3
        apply lintegral_mono_ae
        filter_upwards [hne] with t2 ht2
        have hy : (![t0,t1,t2,t3] : Fin 4 → ℝ) ∈ originalFourCoordinateOffAxis := Or.inl ht2
        rw [hgval _ hy]
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
          (original_off_axis_reverse_normal_mixed_derivative_norm_bound hf _ hy)
      _ = ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ, g ![t0,t1,t2,t3] := by
        apply lintegral_congr
        intro t0
        apply lintegral_congr
        intro t1
        have hcont : Continuous (fun z : ℝ × ℝ => (![t0,t1,z.2,z.1] : Fin 4 → ℝ)) := by
          fun_prop
        exact lintegral_lintegral_swap (hg.comp hcont.measurable).aemeasurable
      _ = ∫⁻ y : Fin 4 → ℝ, g y := hiter
      _ = ∫⁻ y : Fin 4 → ℝ, ‖iteratedFDeriv ℝ 4 f y‖ₑ := hvol

#print axioms original_off_axis_point_bound_by_actual_fourth_derivative_integral
run_cmd Lean.logInfo "AGY30:BOTH_OFF_AXIS_FTC_ORDERS_GIVE_SAME_ACTUAL_FULL_FOUR_DIMENSIONAL_FOURTH_DERIVATIVE_INTEGRAL_BY_MEASURABLE_EXTENSION_AND_TONELLI_NOT_AXIS_SMOOTH_EXTENSION_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalOffAxisFullVolumeIntegral


section OriginalOffAxisLocalH4PointBound
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1200000 in
theorem original_off_axis_four_coordinate_local_h4_point_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (K : Set (Fin 4 → ℝ)) (hK : tsupport f ⊆ K)
    (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    ‖f x‖ₑ ≤ eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume * (volume K) ^ (1/2 : ℝ) := by
  have hg : AEStronglyMeasurable (iteratedFDeriv ℝ 4 f) volume :=
    original_off_axis_continuous_aestronglyMeasurable
      (original_iterated_fderiv_smooth_off_axis hf 4).continuousOn
  have hsup : Function.support (fun y => ‖iteratedFDeriv ℝ 4 f y‖ₑ) ⊆ K := by
    intro y hy
    apply hK
    apply tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) 4
    apply subset_closure
    change ‖iteratedFDeriv ℝ 4 f y‖ₑ ≠ 0 at hy
    change iteratedFDeriv ℝ 4 f y ≠ 0
    intro hzero
    apply hy
    simp only [hzero,← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  calc
    ‖f x‖ₑ ≤ ∫⁻ y : Fin 4 → ℝ, ‖iteratedFDeriv ℝ 4 f y‖ₑ :=
      original_off_axis_point_bound_by_actual_fourth_derivative_integral hf hc x hx
    _ = ∫⁻ y in K, ‖iteratedFDeriv ℝ 4 f y‖ₑ :=
      (setLIntegral_eq_of_support_subset hsup).symm
    _ = eLpNorm (iteratedFDeriv ℝ 4 f) 1 (volume.restrict K) :=
      (eLpNorm_one_eq_lintegral_enorm hg.restrict).symm
    _ ≤ eLpNorm (iteratedFDeriv ℝ 4 f) 2 (volume.restrict K) * (volume K) ^ (1/2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
        (by norm_num) hg.restrict using 1 <;> norm_num
    _ ≤ eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume * (volume K) ^ (1/2 : ℝ) := by
      gcongr
      exact Measure.restrict_le_self

#print axioms original_off_axis_four_coordinate_local_h4_point_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_OFF_AXIS_CINFINITY_COMPACT_SUPPORT_HAS_UNIFORM_H4_POINT_BOUND_BY_SAME_ORIGINAL_FOURTH_DERIVATIVE_L2_AND_FIXED_SUPPORT_VOLUME_NO_DISTANCE_TO_AXIS_CONSTANT_NO_ASSUMED_AXIS_EXTENSION_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalOffAxisLocalH4PointBound


section OriginalOffAxisDominatingIntegral
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1800000 in
theorem original_off_axis_point_bound_by_dominating_measurable_integral
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis)
    {g : (Fin 4 → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (h0 : ∀ y ∈ originalFourCoordinateOffAxis, ‖originalFourCoordinateMixedDerivative f y‖ₑ ≤ g y)
    (h1 : ∀ y ∈ originalFourCoordinateOffAxis, ‖originalFourCoordinateReverseNormalMixedDerivative f y‖ₑ ≤ g y) :
    ‖f x‖ₑ ≤ ∫⁻ y : Fin 4 → ℝ, g y := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hiter : (∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ, g ![t0,t1,t2,t3]) =
      ∫⁻ y : Fin 4 → ℝ, g y := by
    exact (original_pi_lintegral_is_iterated 4 g hg).symm
  by_cases hx3 : x 3 ≠ 0
  · calc
      ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ,
          ‖originalFourCoordinateMixedDerivative f ![t0,t1,t2,t3]‖ₑ :=
        original_four_coordinate_grid_enorm_bound_off_axis_of_third_ne_zero hf hc x hx3
      _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ, g ![t0,t1,t2,t3] := by
        apply lintegral_mono
        intro t0
        apply lintegral_mono
        intro t1
        apply lintegral_mono
        intro t2
        apply lintegral_mono_ae
        filter_upwards [hne] with t3 ht3
        have hy : (![t0,t1,t2,t3] : Fin 4 → ℝ) ∈ originalFourCoordinateOffAxis := Or.inr ht3
        exact h0 _ hy
      _ = ∫⁻ y : Fin 4 → ℝ, g y := hiter
  · have hx2 : x 2 ≠ 0 := hx.resolve_right hx3
    calc
      ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t3 : ℝ, ∫⁻ t2 : ℝ,
          ‖originalFourCoordinateReverseNormalMixedDerivative f ![t0,t1,t2,t3]‖ₑ :=
        original_four_coordinate_grid_enorm_bound_off_axis_of_second_ne_zero hf hc x hx2
      _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t3 : ℝ, ∫⁻ t2 : ℝ, g ![t0,t1,t2,t3] := by
        apply lintegral_mono
        intro t0
        apply lintegral_mono
        intro t1
        apply lintegral_mono
        intro t3
        apply lintegral_mono_ae
        filter_upwards [hne] with t2 ht2
        have hy : (![t0,t1,t2,t3] : Fin 4 → ℝ) ∈ originalFourCoordinateOffAxis := Or.inl ht2
        exact h1 _ hy
      _ = ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ, g ![t0,t1,t2,t3] := by
        apply lintegral_congr
        intro t0
        apply lintegral_congr
        intro t1
        have hcont : Continuous (fun z : ℝ × ℝ => (![t0,t1,z.2,z.1] : Fin 4 → ℝ)) := by
          fun_prop
        exact lintegral_lintegral_swap (hg.comp hcont.measurable).aemeasurable
      _ = ∫⁻ y : Fin 4 → ℝ, g y := hiter

#print axioms original_off_axis_point_bound_by_dominating_measurable_integral
end OriginalOffAxisDominatingIntegral


section OriginalOffAxisMixedL2PointBound
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_off_axis_mixed_derivatives_smooth
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis) :
    ContDiffOn ℝ ∞ (originalFourCoordinateMixedDerivative f) originalFourCoordinateOffAxis ∧
    ContDiffOn ℝ ∞ (originalFourCoordinateReverseNormalMixedDerivative f) originalFourCoordinateOffAxis := by
  have h0 := original_coordinate_derivative_smooth_off_normal_axis hf 0
  have h1 := original_coordinate_derivative_smooth_off_normal_axis h0 1
  exact ⟨original_coordinate_derivative_smooth_off_normal_axis
      (original_coordinate_derivative_smooth_off_normal_axis h1 2) 3,
    original_coordinate_derivative_smooth_off_normal_axis
      (original_coordinate_derivative_smooth_off_normal_axis h1 3) 2⟩

set_option maxHeartbeats 1200000 in
theorem original_off_axis_point_bound_by_two_mixed_integrals
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    ‖f x‖ₑ ≤ (∫⁻ y : Fin 4 → ℝ, ‖originalFourCoordinateMixedDerivative f y‖ₑ) +
      ∫⁻ y : Fin 4 → ℝ, ‖originalFourCoordinateReverseNormalMixedDerivative f y‖ₑ := by
  have hs := original_off_axis_mixed_derivatives_smooth hf
  obtain ⟨g0,hg0,hg0val⟩ := original_off_axis_continuous_enorm_has_measurable_extension hs.1.continuousOn
  obtain ⟨g1,hg1,hg1val⟩ := original_off_axis_continuous_enorm_has_measurable_extension hs.2.continuousOn
  have hb := original_off_axis_point_bound_by_dominating_measurable_integral hf hc x hx (hg0.add hg1)
    (fun y hy => (hg0val y hy).symm.le.trans le_self_add)
    (fun y hy => (hg1val y hy).symm.le.trans le_add_self)
  have he0 : (∫⁻ y, g0 y) = ∫⁻ y : Fin 4 → ℝ, ‖originalFourCoordinateMixedDerivative f y‖ₑ :=
    lintegral_congr_ae (original_four_coordinate_off_axis_ae.mono fun y hy => hg0val y hy)
  have he1 : (∫⁻ y, g1 y) = ∫⁻ y : Fin 4 → ℝ, ‖originalFourCoordinateReverseNormalMixedDerivative f y‖ₑ :=
    lintegral_congr_ae (original_four_coordinate_off_axis_ae.mono fun y hy => hg1val y hy)
  exact hb.trans_eq ((lintegral_add_left hg0 _).trans (congrArg₂ (· + ·) he0 he1))

theorem original_lintegral_enorm_le_L2_on_support
    {E : Type u} [MeasurableSpace E] (μ : Measure E) {f : E → F}
    (hf : AEStronglyMeasurable f μ) (K : Set E) (hs : Function.support f ⊆ K) :
    (∫⁻ y, ‖f y‖ₑ ∂μ) ≤ eLpNorm f 2 (μ.restrict K) * (μ K) ^ (1/2 : ℝ) := by
  have hsup : Function.support (fun y => ‖f y‖ₑ) ⊆ K := by
    intro y hy
    apply hs
    change f y ≠ 0
    intro hz
    apply hy
    simp only [hz,← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  calc
    (∫⁻ y, ‖f y‖ₑ ∂μ) = ∫⁻ y in K, ‖f y‖ₑ ∂μ :=
      (setLIntegral_eq_of_support_subset hsup).symm
    _ = eLpNorm f 1 (μ.restrict K) := (eLpNorm_one_eq_lintegral_enorm hf.restrict).symm
    _ ≤ eLpNorm f 2 (μ.restrict K) * (μ K) ^ (1/2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
        (by norm_num) hf.restrict using 1 <;> norm_num

set_option maxHeartbeats 1200000 in
theorem original_off_axis_four_coordinate_two_mixed_L2_point_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiffOn ℝ ∞ f originalFourCoordinateOffAxis)
    (hc : HasCompactSupport f) (K : Set (Fin 4 → ℝ)) (hK : tsupport f ⊆ K)
    (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    ‖f x‖ₑ ≤ (eLpNorm (originalFourCoordinateMixedDerivative f) 2 (volume.restrict K) +
      eLpNorm (originalFourCoordinateReverseNormalMixedDerivative f) 2 (volume.restrict K)) *
        (volume K) ^ (1/2 : ℝ) := by
  have hs := original_off_axis_mixed_derivatives_smooth hf
  have ht (i : Fin 4) (g : (Fin 4 → ℝ) → F) : tsupport (originalCoordinateDerivative i g) ⊆ tsupport g :=
    tsupport_fderiv_apply_subset ℝ (Pi.single i 1)
  have hsup0 : Function.support (originalFourCoordinateMixedDerivative f) ⊆ K :=
    subset_closure.trans ((ht 3 _).trans ((ht 2 _).trans ((ht 1 _).trans ((ht 0 _).trans hK))))
  have hsup1 : Function.support (originalFourCoordinateReverseNormalMixedDerivative f) ⊆ K :=
    subset_closure.trans ((ht 2 _).trans ((ht 3 _).trans ((ht 1 _).trans ((ht 0 _).trans hK))))
  have h0 := original_lintegral_enorm_le_L2_on_support volume
    (original_off_axis_continuous_aestronglyMeasurable hs.1.continuousOn) K hsup0
  have h1 := original_lintegral_enorm_le_L2_on_support volume
    (original_off_axis_continuous_aestronglyMeasurable hs.2.continuousOn) K hsup1
  exact (original_off_axis_point_bound_by_two_mixed_integrals hf hc x hx).trans
    ((add_le_add h0 h1).trans_eq (add_mul _ _ _).symm)

#print axioms original_off_axis_four_coordinate_two_mixed_L2_point_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_OFF_AXIS_POINT_BOUND_BY_TWO_LITERAL_ORDERED_MIXED_DERIVATIVE_RESTRICTED_L2_NORMS_AND_FIXED_SUPPORT_VOLUME_FOR_NATIVE_GRADED_JET_CONSUMPTION_NOT_GLOBAL_END_BOUND_NOT_PASS"
end OriginalOffAxisMixedL2PointBound


section OriginalModelOpenSmoothGerms
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1400000 in
theorem original_model_four_open_smooth_function_has_global_smooth_germ
    (U : Set (Model 4)) (hU : IsOpen U)
    {f : (Model 4) → F} (hf : ContDiffOn ℝ ∞ f U)
    (x : Model 4) (hx : x ∈ U) :
    ∃ G : (Model 4) → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds hx)
  let b : ContDiffBump x := {
    rIn := r/2
    rOut := r
    rIn_pos := half_pos hr
    rIn_lt_rOut := half_lt_self hr }
  have hbsub : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact hrsub
  let G := fun y => b y • f y
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact b.contDiffAt.smul
        ((hf y hy).contDiffAt (hU.mem_nhds hy))
    · have hyb : y ∉ tsupport b := fun h => hy (hbsub h)
      have hbzero : (b : (Model 4) → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyb
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : F)) y).congr_of_eventuallyEq
      filter_upwards [hbzero] with z hz
      change b z = (0 : ℝ) at hz
      change b z • f z = 0
      rw [hz,zero_smul]
  refine ⟨G,hG,?_⟩
  filter_upwards [b.eventuallyEq_one] with y hy
  change b y = (1 : ℝ) at hy
  change b y • f y = f y
  rw [hy,one_smul]

end OriginalModelOpenSmoothGerms

section OriginalFixedDirectionalGermCalculus
universe w w'
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem original_fixed_directional_iterate_respects_germs
    (dirs : ℕ → E) {f g : E → V 0} {x : E} (h : f =ᶠ[𝓝 x] g) (m : ℕ) :
    originalFixedDirectionalIterate V E dirs f m =ᶠ[𝓝 x]
      originalFixedDirectionalIterate V E dirs g m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    filter_upwards [ih.eventually_nhds] with y hy
    have hy' : originalFixedDirectionalIterate V E dirs f m =ᶠ[𝓝 y]
        originalFixedDirectionalIterate V E dirs g m := hy
    exact congrArg (fun L : E →L[ℝ] V 0 => L (dirs m))
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hy')

theorem original_fixed_directional_iterate_smooth_on_open
    (dirs : ℕ → E) (U : Set E) (hU : IsOpen U) (f : E → V 0)
    (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    ContDiffOn ℝ ∞ (originalFixedDirectionalIterate V E dirs f m) U := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    intro x hx
    exact ((((ih x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt

end OriginalFixedDirectionalGermCalculus

section OriginalOffAxisModelCalculus
universe w
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]

def originalModelFourOffAxis : Set (Model 4) :=
  originalFourCoordinateToModel.symm ⁻¹' originalFourCoordinateOffAxis

theorem original_model_four_off_axis_isOpen : IsOpen originalModelFourOffAxis :=
  original_four_coordinate_off_axis_isOpen.preimage originalFourCoordinateToModel.symm.continuous

def originalFourReverseNormalCoordinateDirections (j : ℕ) : Fin 4 → ℝ :=
  if j = 2 then Pi.single 3 1 else if j = 3 then Pi.single 2 1 else originalFourCoordinateDirections j

def originalModelFourReverseNormalCoordinateDirections (j : ℕ) : Model 4 :=
  originalFourCoordinateToModel (originalFourReverseNormalCoordinateDirections j)

theorem original_model_four_off_axis_continuous_aestronglyMeasurable
    {f : Model 4 → V 0} (hf : ContinuousOn f originalModelFourOffAxis) :
    AEStronglyMeasurable f volume := by
  have hp : MeasurePreserving originalFourCoordinateToModel (volume : Measure (Fin 4 → ℝ)) volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  apply (hp.aestronglyMeasurable_comp_iff originalFourCoordinateToModel.toHomeomorph.measurableEmbedding).mp
  apply original_off_axis_continuous_aestronglyMeasurable
  apply hf.comp originalFourCoordinateToModel.continuous.continuousOn
  intro y hy
  simpa only [originalModelFourOffAxis,mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy

set_option maxHeartbeats 1800000 in
theorem original_off_axis_fixed_directional_iterate_comp_model
    (dirs : ℕ → (Fin 4 → ℝ)) {f : Model 4 → V 0}
    (hf : ContDiffOn ℝ ∞ f originalModelFourOffAxis) (m : ℕ)
    (x : Fin 4 → ℝ) (hx : x ∈ originalFourCoordinateOffAxis) :
    originalFixedDirectionalIterate V (Fin 4 → ℝ) dirs (f ∘ originalFourCoordinateToModel) m x =
      originalFixedDirectionalIterate V (Model 4) (fun j => originalFourCoordinateToModel (dirs j)) f m
        (originalFourCoordinateToModel x) := by
  let e := originalFourCoordinateToModel
  have hex : e x ∈ originalModelFourOffAxis := by
    change e.symm (e x) ∈ originalFourCoordinateOffAxis
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  obtain ⟨G,hG,hgerm⟩ := original_model_four_open_smooth_function_has_global_smooth_germ
    originalModelFourOffAxis original_model_four_off_axis_isOpen hf (e x) hex
  have hcomp : G ∘ e =ᶠ[𝓝 x] f ∘ e := hgerm.comp_tendsto (e.continuous.tendsto x)
  have h0 := (original_fixed_directional_iterate_respects_germs V (Fin 4 → ℝ) dirs hcomp m).eq_of_nhds
  have h1 := (original_fixed_directional_iterate_respects_germs V (Model 4)
    (fun j => e (dirs j)) hgerm m).eq_of_nhds
  calc
    _ = originalFixedDirectionalIterate V (Fin 4 → ℝ) dirs (G ∘ e) m x := h0.symm
    _ = originalFixedDirectionalIterate V (Model 4) (fun j => e (dirs j)) G m (e x) :=
      congrFun (original_fixed_directional_iterate_comp_linear V (Fin 4 → ℝ) (Model 4)
        dirs e.toContinuousLinearMap G hG m) x
    _ = _ := h1

#print axioms original_off_axis_fixed_directional_iterate_comp_model
run_cmd Lean.logInfo "AGY30:OFF_AXIS_MODEL4_SMOOTH_GERMS_AND_ALL_FINITE_ORDERED_DIRECTIONAL_DERIVATIVES_USE_ACTUAL_WITHLP_LINEAR_COORDINATE_MAP_AND_LITERAL_FRECHET_GERM_LOCALITY_NOT_AXIS_EXTENSION_NOT_PASS"
end OriginalOffAxisModelCalculus


section OriginalOffAxisModelMixedL2PointBound
universe w
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]

set_option maxHeartbeats 2400000 in
theorem original_off_axis_model_four_two_mixed_L2_point_bound
    (f : Model 4 → V 0) (hf : ContDiffOn ℝ ∞ f originalModelFourOffAxis)
    (hc : HasCompactSupport f) (K : Set (Model 4)) (hK : IsCompact K)
    (hs : tsupport f ⊆ K) (x : Model 4) (hx : x ∈ originalModelFourOffAxis) :
    ‖f x‖ₑ ≤
      (eLpNorm (originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections f 4)
        2 (volume.restrict K) +
       eLpNorm (originalFixedDirectionalIterate V (Model 4) originalModelFourReverseNormalCoordinateDirections f 4)
        2 (volume.restrict K)) * (volume K) ^ (1/2 : ℝ) := by
  let e := originalFourCoordinateToModel
  let h := f ∘ e
  let H0 := originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections f 4
  let H1 := originalFixedDirectionalIterate V (Model 4) originalModelFourReverseNormalCoordinateDirections f 4
  have hh : ContDiffOn ℝ ∞ h originalFourCoordinateOffAxis := by
    apply hf.comp e.contDiff.contDiffOn
    intro y hy
    change e.symm (e y) ∈ originalFourCoordinateOffAxis
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hhc : HasCompactSupport h := hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have hKs : tsupport h ⊆ e ⁻¹' K := by
    apply closure_minimal _ (hK.isClosed.preimage e.continuous)
    intro y hy
    exact hs (subset_closure hy)
  have hp : MeasurePreserving e (volume : Measure (Fin 4 → ℝ)) volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  have hpK := hp.restrict_preimage hK.measurableSet
  have hvol : volume (e ⁻¹' K) = volume K := hp.measure_preimage hK.measurableSet.nullMeasurableSet
  have hH0 : AEStronglyMeasurable H0 volume :=
    original_model_four_off_axis_continuous_aestronglyMeasurable V
      (original_fixed_directional_iterate_smooth_on_open V (Model 4) originalModelFourCoordinateDirections
        originalModelFourOffAxis original_model_four_off_axis_isOpen f hf 4).continuousOn
  have hH1 : AEStronglyMeasurable H1 volume :=
    original_model_four_off_axis_continuous_aestronglyMeasurable V
      (original_fixed_directional_iterate_smooth_on_open V (Model 4) originalModelFourReverseNormalCoordinateDirections
        originalModelFourOffAxis original_model_four_off_axis_isOpen f hf 4).continuousOn
  have he0 : originalFourCoordinateMixedDerivative h =ᵐ[volume.restrict (e ⁻¹' K)] H0 ∘ e := by
    filter_upwards [ae_restrict_of_ae original_four_coordinate_off_axis_ae] with y hy
    exact original_off_axis_fixed_directional_iterate_comp_model V originalFourCoordinateDirections hf 4 y hy
  have he1 : originalFourCoordinateReverseNormalMixedDerivative h =ᵐ[volume.restrict (e ⁻¹' K)] H1 ∘ e := by
    filter_upwards [ae_restrict_of_ae original_four_coordinate_off_axis_ae] with y hy
    exact original_off_axis_fixed_directional_iterate_comp_model V originalFourReverseNormalCoordinateDirections hf 4 y hy
  have heLp0 : eLpNorm (originalFourCoordinateMixedDerivative h) 2 (volume.restrict (e ⁻¹' K)) =
      eLpNorm H0 2 (volume.restrict K) :=
    (eLpNorm_congr_ae he0).trans (eLpNorm_comp_measurePreserving hH0.restrict hpK)
  have heLp1 : eLpNorm (originalFourCoordinateReverseNormalMixedDerivative h) 2 (volume.restrict (e ⁻¹' K)) =
      eLpNorm H1 2 (volume.restrict K) :=
    (eLpNorm_congr_ae he1).trans (eLpNorm_comp_measurePreserving hH1.restrict hpK)
  have hb := original_off_axis_four_coordinate_two_mixed_L2_point_bound hh hhc
    (e ⁻¹' K) hKs (e.symm x) hx
  have hpoint : h (e.symm x) = f x := by simp only [h,Function.comp_apply,e.apply_symm_apply]
  rw [hpoint,hvol,heLp0,heLp1] at hb
  exact hb

#print axioms original_off_axis_model_four_two_mixed_L2_point_bound
run_cmd Lean.logInfo "AGY30:OFF_AXIS_MODEL4_POINT_BOUND_USES_TWO_ACTUAL_ORDERED_DIRECTIONAL_L2_NORMS_WITH_LITERAL_WITHLP_MEASURE_PRESERVATION_AND_NO_AXIS_DISTANCE_CONSTANT_NOT_GLOBAL_NATIVE_END_H4_NOT_PASS"
end OriginalOffAxisModelMixedL2PointBound


section OriginalOffAxisNativeCoverJetFormulas

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
theorem original_general_tensor_covariant_cover_pullback_formula_off_axis
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := G) ν C.chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
        F z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ∀ (gc : SmoothMetric (n := 4) (Model 4)) (f : Model 4 → ASDGeometry.Complement G)
      (U : Set (Model 4)) (hU : IsOpen U)
      (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C.chart),
      (∀ (w : Model 4) (hw : w ∈ U), f w = ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩) →
      (∀ w ∈ U, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f w) →
      (∀ w ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f w).IsInvertible) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ U →
    ∀ (X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) →
      (∀ i, CovariantSobolev.leviCivitaFormula gc (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i))
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val =
          _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (CovariantSobolev.leviCivitaFormula g (Y i) X) z.val) →
      let x := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X z.val)
      let y := fun i => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i) z.val)
      C.fiberIsometry z (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT
        (ASDAdjoint.coverPoint ν C.chart z)
          (Fin.cons (X (ASDAdjoint.coverPoint ν C.chart z)) (fun i => Y i (ASDAdjoint.coverPoint ν C.chart z)))) =
        (fderiv ℝ F z.val x) y + B z.val x (F z.val y) -
          ∑ i : Fin p, F z.val (Function.update y i (originalCoverChristoffel gc z.val x (y i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB p T hT F hF hread gc f U hU hUOff hpoint hf hfi z hz X Y hX hY hLC
  let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  let pY := fun i => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i)
  let xc := fun w => NormedSpace.fromTangentSpace (𝕜 := ℝ) w (pX w)
  let yc := fun i w => NormedSpace.fromTangentSpace (𝕜 := ℝ) w (pY i w)
  let σ : ASDAdjoint.Section E := fun q => T q (fun i => Y i q)
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_tensor_evaluated_on_global_fields E J T hT Y hY
  have hσread (w : Model 4) (hw : w ∈ U) : F w (fun i => yc i w) =
      C.fiberIsometry ⟨w,hUOff hw⟩ (σ (ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩)) :=
    original_tensor_cover_pullback_value E C p T F hread f U hU hUOff hpoint
      ⟨w,hUOff hw⟩ hw (hf w hw) (hfi w hw) Y
  have hd := actual_cover_connection_on_scalar_local_germ E J A D C B hB σ hσ
    (fun w => F w (fun i => yc i w)) U hU hUOff hσread z hz (xc z.val)
  have hx := original_cover_tangent_on_pulled_back_field G ν C.chart f U hU hUOff hpoint
    z hz (hf z.val hz) (hfi z.val hz) X
  change ASDAdjoint.coverTangent ν C.chart z (xc z.val) = X (ASDAdjoint.coverPoint ν C.chart z) at hx
  rw [hx] at hd
  have he := original_native_tensor_derivative_evaluation E J g D.val T hT
    (ASDAdjoint.coverPoint ν C.chart z) X Y
    (hX.contMDiffAt.mdifferentiableAt (by simp))
    (fun i => (hY i).contMDiffAt.mdifferentiableAt (by simp))
  have hc (i : Fin p) :
      F z.val (Function.update (fun j => yc j z.val) i
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (CovariantSobolev.leviCivitaFormula gc (pY i) pX z.val))) =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j
          (ASDAdjoint.coverPoint ν C.chart z))) := by
    have hargs : Function.update (fun j => yc j z.val) i
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (CovariantSobolev.leviCivitaFormula gc (pY i) pX z.val)) =
        fun j => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f
            (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j) z.val) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self]
        rw [hLC i]
      · simp only [Function.update_of_ne hji]
        rfl
    rw [hargs]
    exact original_tensor_cover_pullback_value E C p T F hread f U hU hUOff hpoint
      z hz (hf z.val hz) (hfi z.val hz) (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X))
  have hFd : DifferentiableAt ℝ F z.val :=
    (hF.contDiffAt (C.offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
  have hyd (i : Fin p) : DifferentiableAt ℝ (yc i) z.val := by
    have hp : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun w => (⟨w,pY i w⟩ : TangentBundle (𝓡 4) (Model 4))) z.val :=
      (hY i).contMDiffAt.mpullback_vectorField_preimage (hf z.val hz) (hfi z.val hz) (by simp)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp hp).differentiableAt (by simp)
  have hs : (∑ i : Fin p, C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
      (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j
        (ASDAdjoint.coverPoint ν C.chart z)))) =
      ∑ i : Fin p, F z.val (Function.update (fun j => yc j z.val) i
        (fderiv ℝ (yc i) z.val (xc z.val) + originalCoverChristoffel gc z.val (xc z.val) (yc i z.val))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hc i, original_model_levi_civita_derivative_add_christoffel]
  change C.fiberIsometry z _ = (fderiv ℝ F z.val (xc z.val)) (fun i => yc i z.val) +
    B z.val (xc z.val) (F z.val (fun i => yc i z.val)) -
      ∑ i : Fin p, F z.val (Function.update (fun j => yc j z.val) i
        (originalCoverChristoffel gc z.val (xc z.val) (yc i z.val)))
  rw [he, map_sub, map_sum, hd, hs]
  exact original_model_tensor_covariant_cancellation p F yc B
    (fun w x y => originalCoverChristoffel gc w x y) z.val (xc z.val) hFd hyd


#print axioms original_general_tensor_covariant_cover_pullback_formula_off_axis

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
theorem original_cover_tensor_step_reads_same_native_tensor_off_axis
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := G) ν C.chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
        F z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ∀ (gc : SmoothMetric (n := 4) (Model 4)) (e : Model 4 → ASDGeometry.Complement G)
      (U : Set (Model 4)) (hU : IsOpen U)
      (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C.chart),
      (∀ (w : Model 4) (hw : w ∈ U), e w = ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩) →
      (∀ w ∈ U, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e w) →
      (∀ w ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e w).IsInvertible) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ U →
      (∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
        MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))
          (e z.val) →
        MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))
          (e z.val) →
        CovariantSobolev.leviCivitaFormula gc (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y)
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e X) z.val =
          _root_.VectorField.mpullback (𝓡 4) (𝓡 4) e (CovariantSobolev.leviCivitaFormula g Y X) z.val) →
      ∀ v : Fin (p+1) → Model 4,
        originalCoverCovariantTensorStep p F B (originalCoverChristoffelLinear gc) z.val v =
          C.fiberIsometry z (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT
            (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB p T hT F hF hread gc e U hU hUOff hpoint hf hfi z hz hLC v
  let q := ASDAdjoint.coverPoint ν C.chart z
  obtain ⟨X,hX,hXval⟩ := original_global_smooth_vector_field_with_value q (ASDAdjoint.coverTangent ν C.chart z (v 0))
  have hex (i : Fin p) := original_global_smooth_vector_field_with_value q
    (ASDAdjoint.coverTangent ν C.chart z (v i.succ))
  choose Y hY hYval using hex
  have hgerm : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg Subtype.val (hpoint w hw)
  have hcoords (W : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (a : Model 4) (ha : W q = ASDAdjoint.coverTangent ν C.chart z a) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e W z.val) = a := by
    apply original_pullback_coordinates_from_native_value e z.val (hfi z.val hz) W a
    have hd := original_complement_cover_mfderiv_eq_native_coverTangent G ν C.chart z e (hf z.val hz) hgerm a
    have hb : @Eq (Model 4) (W (e z.val)) (W q) :=
      congrArg (fun t : ASDGeometry.Complement G => (show Model 4 from W t)) (hpoint z.val hz)
    exact hb.trans (ha.trans hd.symm)
  have hx := hcoords X (v 0) hXval
  have hy : (fun i : Fin p => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e (Y i) z.val)) = Fin.tail v := by
    funext i
    exact hcoords (Y i) (v i.succ) (hYval i)
  have hformula := original_general_tensor_covariant_cover_pullback_formula_off_axis E J g A D C B hB p T hT F hF hread
    gc e U hU hUOff hpoint hf hfi z hz X Y hX hY
    (fun i => hLC X (Y i) (hX.contMDiffAt.mdifferentiableAt (by simp))
      ((hY i).contMDiffAt.mdifferentiableAt (by simp)))
  dsimp only at hformula
  rw [hx,hy] at hformula
  have hyvalue (i : Fin p) : NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e (Y i) z.val) = Fin.tail v i :=
    hcoords (Y i) (v i.succ) (hYval i)
  simp only [hyvalue] at hformula
  have hv : Fin.cons (X q) (fun i => Y i q) = fun i => ASDAdjoint.coverTangent ν C.chart z (v i) := by
    funext i
    exact Fin.cases hXval (fun j => hYval j) i
  rw [hv] at hformula
  have hsplit : Fin.cons (v 0) (Fin.tail v) = v := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hstep := original_cover_covariant_tensor_step_value p F B (originalCoverChristoffelLinear gc)
    z.val (v 0) (Fin.tail v)
  rw [hsplit] at hstep
  simp only [original_cover_christoffel_linear_value] at hstep
  exact hstep.trans hformula.symm


#print axioms original_cover_tensor_step_reads_same_native_tensor_off_axis

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_supplies_all_native_cover_tensor_jet_families_off_axis
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ s : Completion.Surface disk,
      ∃ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
        (gc : SmoothMetric (n := 4) (Model 4)),
        ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
          S.reference.val.val S.nativeAdjoint B ∧
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
            (u v : Model 4),
          gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
            (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v)) ∧
        ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
          (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
          (F : Model 4 → OriginalCoverTensorSpace p),
          ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) →
          (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
            (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
              (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
                (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
          (∀ j : ℕ, ContDiffOn ℝ ∞
            (originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j)
              (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)) ∧
          ∀ (j : ℕ) (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
            (v : Fin (CovariantSobolev.tensorRank p j) → Model 4),
            originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j z.val v =
              (S.atlas.charts s).fiberIsometry z
                (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                  S.reference.val.val S.nativeAdjoint T hT j
                    (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
                      (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s
  obtain ⟨B,hB⟩ := hS.coverConnection s
  obtain ⟨gc,hgc⟩ := same_original_raw_cover_levi_civita_data S hS s
  have hcoverMetric (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
      (u v : Model 4) :
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
      S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
        (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
        (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v) := by
    obtain ⟨e,U,hU,hz,hUOff,hUe,hpoint,hf,hfi,hmetric,hLC⟩ := hgc z
    have hgerm : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
        ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact congrArg Subtype.val (hpoint ⟨w,hUOff hw⟩ hw)
    have hd (a : Model 4) := original_complement_cover_mfderiv_eq_native_coverTangent
      S.completion ν (S.atlas.charts s).chart z e (hf z.val hz) hgerm a
    have h := hmetric z.val hz ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
    rw [hd u,hd v] at h
    have hb := congrArg (fun q : ASDGeometry.Complement S.completion =>
      S.metricData.metric.tensor q
        (show Model 4 from ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
        (show Model 4 from ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v)) (hpoint z hz)
    exact h.trans hb
  refine ⟨B,gc,hB,hcoverMetric,?_⟩
  intro p T hT F hF hread
  have hfamily (j : ℕ) := original_cover_covariant_tensor_jet_family_smooth p
    (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
    (S.atlas.charts s).offAxis_open F B (originalCoverChristoffelLinear gc)
    hF (hB.1.mono (fun z hz => hz.1)) (original_cover_christoffel_linear_smooth gc).contDiffOn j
  refine ⟨hfamily,?_⟩
  intro j
  induction j with
  | zero => exact hread
  | succ j ih =>
    intro z v
    let Tj := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j
    have hTj := AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j
    obtain ⟨e,U,hU,hz,hUOff,hUe,hpoint,hf,hfi,hmetric,hLC⟩ := hgc z
    have hpoint' (w : Model 4) (hw : w ∈ U) : e w =
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨w,hUOff hw⟩ := hpoint ⟨w,hUOff hw⟩ hw
    have h := original_cover_tensor_step_reads_same_native_tensor_off_axis S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (S.atlas.charts s) B hB
      (CovariantSobolev.tensorRank p j) Tj hTj
      (originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j)
      (hfamily j) ih gc e U hU hUOff hpoint' hf hfi z hz
      (fun X Y hX hY => hLC z.val hz X Y hX hY) v
    change originalCoverCovariantTensorStep (CovariantSobolev.tensorRank p j)
      (originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j) B
      (originalCoverChristoffelLinear gc) z.val v = _
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
    exact h


#print axioms same_original_raw_supplies_all_native_cover_tensor_jet_families_off_axis

run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_SUPPLIES_ALL_FINITE_NATIVE_COVER_JET_VALUES_FOR_OFF_AXIS_SMOOTH_LIFTS_WITHOUT_ASSUMING_AXIS_REGULARITY_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalOffAxisNativeCoverJetFormulas


section OriginalOffAxisCoverMixedBound
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

theorem original_model_four_off_axis_iff (z : Model 4) :
    z ∈ originalModelFourOffAxis ↔ ASDGeometry.normalProjection z ≠ 0 := by
  change (z 2 ≠ 0 ∨ z 3 ≠ 0) ↔ ASDGeometry.normalProjection z ≠ 0
  constructor
  · intro hz hzero
    obtain ⟨h2,h3⟩ := (original_normal_projection_zero_iff z).mp hzero
    exact hz.elim (fun h => h h2) (fun h => h h3)
  · intro hz
    by_contra hn
    push_neg at hn
    exact hz ((original_normal_projection_zero_iff z).mpr hn)

theorem original_model_four_off_axis_ae :
    ∀ᵐ z : Model 4 ∂volume, z ∈ originalModelFourOffAxis :=
  original_normal_axis_ae_nonzero.mono (fun z hz => (original_model_four_off_axis_iff z).mpr hz)

theorem original_cover_off_axis_is_intersection
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDAdjoint.OffAxisSource (G := G) ν C =
      ASDGeometry.uniformizingSource G ν C ∩ originalModelFourOffAxis := by
  rw [original_off_axis_source_eq]
  ext z
  exact and_congr_right (fun _ => (original_model_four_off_axis_iff z).symm)

set_option synthInstance.maxHeartbeats 100000 in
theorem original_cover_covariant_tensor_jet_family_respects_germs
    (p : ℕ) {F H : Model 4 → OriginalCoverTensorSpace p} {x : Model 4}
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (h : F =ᶠ[𝓝 x] H) (j : ℕ) :
    originalCoverCovariantTensorJetFamily p F B Γ j =ᶠ[𝓝 x]
      originalCoverCovariantTensorJetFamily p H B Γ j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    filter_upwards [ih, ih.eventually_nhds] with y hy hnear
    have hnear' : originalCoverCovariantTensorJetFamily p F B Γ j =ᶠ[𝓝 y]
        originalCoverCovariantTensorJetFamily p H B Γ j := hnear
    change originalCoverCovariantTensorStep _ _ _ _ y = originalCoverCovariantTensorStep _ _ _ _ y
    dsimp only [originalCoverCovariantTensorStep]
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hnear',hy]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem original_cover_compact_uniform_mixed_derivative_estimate_off_axis (p : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (dirs : ℕ → Model 4) (χ : Model 4 → ℝ) (hχ : ContDiffOn ℝ ∞ χ U)
    (m : ℕ) (Q : Set (Model 4)) (hQ : IsCompact Q) (hs : Q ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F (U ∩ originalModelFourOffAxis) →
      ∀ x ∈ Q ∩ originalModelFourOffAxis,
      ‖originalFixedDirectionalIterate (OriginalCoverJetSpace p) (Model 4) dirs
        (fun y => χ y • F y) m x‖ ≤
        C * ∑ j : Fin (m+1), ‖originalCoverCovariantTensorJetFamily p F B Γ j.val x‖ := by
  obtain ⟨C,hC,hCb⟩ := original_cover_compact_uniform_mixed_derivative_estimate
    p U hU B Γ hB hΓ dirs χ hχ m Q hQ hs
  refine ⟨C,hC,?_⟩
  intro F hF x hx
  obtain ⟨H,hH,hgerm⟩ := original_model_four_open_smooth_function_has_global_smooth_germ
    (U ∩ originalModelFourOffAxis) (hU.inter original_model_four_off_axis_isOpen) hF x ⟨hs hx.1,hx.2⟩
  have hprod : (fun y => χ y • H y) =ᶠ[𝓝 x] (fun y => χ y • F y) :=
    hgerm.mono (fun y hy => congrArg (fun v : OriginalCoverTensorSpace p => χ y • v) hy)
  have hdir := (original_fixed_directional_iterate_respects_germs (OriginalCoverJetSpace p)
    (Model 4) dirs hprod m).eq_of_nhds
  have hjet (j : ℕ) :=
    (original_cover_covariant_tensor_jet_family_respects_germs p B Γ hgerm j).eq_of_nhds
  calc
    _ = ‖originalFixedDirectionalIterate (OriginalCoverJetSpace p) (Model 4) dirs
        (fun y => χ y • H y) m x‖ := congrArg norm hdir.symm
    _ ≤ C * ∑ j : Fin (m+1), ‖originalCoverCovariantTensorJetFamily p H B Γ j.val x‖ :=
      hCb H hH.contDiffOn x hx.1
    _ = _ := congrArg (fun t => C*t) (Finset.sum_congr rfl fun j _ => congrArg norm (hjet j.val))

#print axioms original_cover_compact_uniform_mixed_derivative_estimate_off_axis
run_cmd Lean.logInfo "AGY30:GEOMETRY_ONLY_COMPACT_NATIVE_COVER_GRADED_MIXED_DERIVATIVE_CONSTANTS_APPLY_TO_OFF_AXIS_SMOOTH_LIFTS_BY_ACTUAL_IDENTICAL_GERMS_NOT_ASSUMED_AXIS_EXTENSION_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalOffAxisCoverMixedBound


section OriginalOffAxisCoverMeasurability
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_model_four_off_axis_continuousOn_aestronglyMeasurable_on_compact
    (U : Set (Model 4)) (hU : IsOpen U) {f : Model 4 → F}
    (hf : ContinuousOn f (U ∩ originalModelFourOffAxis))
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hs : Q ⊆ U) :
    AEStronglyMeasurable f (volume.restrict Q) := by
  have hm := hf.aestronglyMeasurable (μ := volume.restrict Q)
    (hU.inter original_model_four_off_axis_isOpen).measurableSet
  have ha : ∀ᵐ x ∂volume.restrict Q, x ∈ U ∩ originalModelFourOffAxis := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae original_model_four_off_axis_ae] with x hx hxa
    exact ⟨hs hx,hxa⟩
  rw [Measure.restrict_eq_self_of_ae_mem ha] at hm
  exact hm

theorem original_model_four_supported_scalar_product_smooth_off_axis
    (U : Set (Model 4)) (hU : IsOpen U) (χ : Model 4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) (f : Model 4 → F)
    (hf : ContDiffOn ℝ ∞ f (U ∩ originalModelFourOffAxis)) :
    ContDiffOn ℝ ∞ (fun y => χ y • f y) originalModelFourOffAxis := by
  intro x hx
  by_cases hy : x ∈ U
  · exact (hχ.contDiffAt.smul ((hf x ⟨hy,hx⟩).contDiffAt
      ((hU.inter original_model_four_off_axis_isOpen).mem_nhds ⟨hy,hx⟩))).contDiffWithinAt
  · have hn : x ∉ tsupport χ := fun h => hy (hs h)
    have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    have hAt : ContDiffAt ℝ ∞ (fun y => χ y • f y) x := by
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : F)) x).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      change χ y = (0 : ℝ) at hy
      rw [hy,zero_smul]
    exact hAt.contDiffWithinAt

end OriginalOffAxisCoverMeasurability

section SameOriginalRawOffAxisCoverLpNorm
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem same_original_raw_off_axis_cover_tensor_eLpNorm_by_native_CFC
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
      AEStronglyMeasurable (fun x => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
          ASDDomains.coefficientBasis (T x)) S.measure →
      ∀ (F : Model 4 → OriginalCoverTensorSpace p),
        ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) →
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
      eLpNorm F 2 (volume.restrict Q) ≤ ENNReal.ofReal C *
        eLpNorm (fun x => CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
            ASDDomains.coefficientBasis (T x)) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p Q hQ hQU
  obtain ⟨c,M,hc,hM,hbound⟩ := same_original_raw_cover_tensor_L2_by_native_CFC S hS s q p Q hQ hQU
  refine ⟨M / Real.sqrt c,div_pos hM (Real.sqrt_pos.2 hc),?_⟩
  intro T hT F hFs hF
  have hm : AEStronglyMeasurable F (volume.restrict Q) := by
    apply original_model_four_off_axis_continuousOn_aestronglyMeasurable_on_compact
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
      (S.atlas.charts s).uniformizing_open _ Q hQ hQU
    rw [← original_cover_off_axis_is_intersection]
    exact hFs.continuousOn
  exact original_positive_weighted_L2_square_finite_constant (volume.restrict Q) F hm c M hc hM.le
    (eLpNorm (fun x => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric x ASDDomains.coefficientBasis (T x)) 2 S.measure)
    (hbound T hT F hF)

#print axioms same_original_raw_off_axis_cover_tensor_eLpNorm_by_native_CFC
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_CFC_L2_CONTROLS_ACTUAL_OFF_AXIS_SMOOTH_COVER_TENSOR_RESTRICTED_L2_WITH_GEOMETRY_CONSTANT_CHOSEN_BEFORE_TENSOR_NO_FULL_AXIS_SMOOTHNESS_ASSUMPTION_NOT_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawOffAxisCoverLpNorm


section SameOriginalRawOffAxisCoverCutoffNativeL2
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 3600000 in
theorem same_original_raw_off_axis_cover_cutoff_point_bound_by_native_jet_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 5, AEStronglyMeasurable (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)) S.measure) →
    ∀ (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
    ∀ x : Model 4, x ∈ originalModelFourOffAxis → χ x = 1 →
      ‖F x‖ₑ ≤ C * ∑ j : Fin 5, eLpNorm (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p χ hχ hc hs
  let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hU : IsOpen U := (S.atlas.charts s).uniformizing_open
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families_off_axis S hS s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  obtain ⟨L0,hL0,hLb0⟩ := original_cover_compact_uniform_mixed_derivative_estimate_off_axis p U hU B Γ hB.1 hΓ
    originalModelFourCoordinateDirections χ hχ.contDiffOn 4 (tsupport χ) hc hs
  obtain ⟨L1,hL1,hLb1⟩ := original_cover_compact_uniform_mixed_derivative_estimate_off_axis p U hU B Γ hB.1 hΓ
    originalModelFourReverseNormalCoordinateDirections χ hχ.contDiffOn 4 (tsupport χ) hc hs
  have hex (j : Fin 5) := same_original_raw_off_axis_cover_tensor_eLpNorm_by_native_CFC
    S hS s q (CovariantSobolev.tensorRank p j.val) (tsupport χ) hc hs
  choose M hM hMb using hex
  let Mt := ∑ j : Fin 5, ENNReal.ofReal (M j)
  let v := (volume (tsupport χ)) ^ (1/2 : ℝ)
  have hMt : Mt ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => ENNReal.ofReal_ne_top)
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc.measure_lt_top.ne
  refine ⟨(ENNReal.ofReal L0 + ENNReal.ofReal L1)*Mt*v,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hMt) hv,?_⟩
  intro T hT hNative F hFs hF x hx hχx
  let V := OriginalCoverJetSpace p
  let f := originalCoverCovariantTensorJetFamily p F B Γ
  obtain ⟨hfs,hfr⟩ := hfamily p T hT F hFs hF
  have hFs' : ContDiffOn ℝ ∞ F (U ∩ originalModelFourOffAxis) := by
    rw [← original_cover_off_axis_is_intersection]
    exact hFs
  let G := fun y => χ y • F y
  let H0 := originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections G 4
  let H1 := originalFixedDirectionalIterate V (Model 4) originalModelFourReverseNormalCoordinateDirections G 4
  have hGs : ContDiffOn ℝ ∞ G originalModelFourOffAxis :=
    original_model_four_supported_scalar_product_smooth_off_axis U hU χ hχ hs F hFs'
  have hH0 : AEStronglyMeasurable H0 (volume.restrict (tsupport χ)) :=
    (original_model_four_off_axis_continuous_aestronglyMeasurable V
      (original_fixed_directional_iterate_smooth_on_open V (Model 4) originalModelFourCoordinateDirections
        originalModelFourOffAxis original_model_four_off_axis_isOpen G hGs 4).continuousOn).restrict
  have hH1 : AEStronglyMeasurable H1 (volume.restrict (tsupport χ)) :=
    (original_model_four_off_axis_continuous_aestronglyMeasurable V
      (original_fixed_directional_iterate_smooth_on_open V (Model 4) originalModelFourReverseNormalCoordinateDirections
        originalModelFourOffAxis original_model_four_off_axis_isOpen G hGs 4).continuousOn).restrict
  have hfm (j : Fin 5) : AEStronglyMeasurable (f j.val) (volume.restrict (tsupport χ)) := by
    apply original_model_four_off_axis_continuousOn_aestronglyMeasurable_on_compact U hU _ (tsupport χ) hc hs
    rw [← original_cover_off_axis_is_intersection]
    exact (hfs j.val).continuousOn
  have hb0 : ∀ᵐ z ∂volume.restrict (tsupport χ), ‖H0 z‖ ≤ L0 * ∑ j : Fin 5, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet,
      ae_restrict_of_ae original_model_four_off_axis_ae] with z hz hza
    exact hLb0 F hFs' z ⟨hz,hza⟩
  have hb1 : ∀ᵐ z ∂volume.restrict (tsupport χ), ‖H1 z‖ ≤ L1 * ∑ j : Fin 5, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet,
      ae_restrict_of_ae original_model_four_off_axis_ae] with z hz hza
    exact hLb1 F hFs' z ⟨hz,hza⟩
  have hL20 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 4 f hfm H0 hH0 L0 hb0
  have hL21 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 4 f hfm H1 hH1 L1 hb1
  let N := fun j : Fin 5 => eLpNorm (fun q => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j.val q)) 2 S.measure
  have hjL2 (j : Fin 5) : eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) ≤ Mt * N j := by
    have h := hMb j (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j.val) (hNative j) (f j.val) (hfs j.val) (hfr j.val)
    have hMj : ENNReal.ofReal (M j) ≤ Mt :=
      Finset.single_le_sum (fun i _ => (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (M i) from zero_le))
        (Finset.mem_univ j)
    exact h.trans (by gcongr)
  have hsum : (∑ j : Fin 5, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) ≤ Mt * ∑ j : Fin 5, N j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hjL2 j)
  have hpoint := original_off_axis_model_four_two_mixed_L2_point_bound V G hGs hc.smul_right
    (tsupport χ) hc (tsupport_smul_subset_left χ F) x hx
  have hGx : G x = F x := by simp only [G,hχx,one_smul]
  rw [hGx] at hpoint
  calc
    _ ≤ (eLpNorm H0 2 (volume.restrict (tsupport χ)) +
        eLpNorm H1 2 (volume.restrict (tsupport χ))) * v := hpoint
    _ ≤ (ENNReal.ofReal L0 * (Mt * ∑ j : Fin 5, N j) +
        ENNReal.ofReal L1 * (Mt * ∑ j : Fin 5, N j)) * v := by
      gcongr
      · exact hL20.trans (by gcongr)
      · exact hL21.trans (by gcongr)
    _ = _ := by
      rw [← add_mul]
      dsimp only [N]
      ac_rfl

#print axioms same_original_raw_off_axis_cover_cutoff_point_bound_by_native_jet_L2
run_cmd Lean.logInfo "AGY30:SAME_RAW_COMPACT_COVER_CUTOFF_POINT_BOUND_FOR_OFF_AXIS_SMOOTH_LIFT_BY_SAME_ACTUAL_NATIVE_JET_L2_THROUGH_ORDER4_GEOMETRY_CONSTANT_BEFORE_TENSOR_NOT_GLOBAL_TWO_END_H4_NOT_PASS"
end SameOriginalRawOffAxisCoverCutoffNativeL2


end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
