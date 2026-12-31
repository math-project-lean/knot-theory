import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeSobolevLocalization

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 1523--1708; declarations and proofs below are unchanged. -/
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankActualTimeLocalNorms

universe u

/-- The actual partial time pullback is linear in the complete original
tensor, including every tensor slot. -/
def sameActualEndTensorPullbackLinear
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (side : Bool) (f : ASDGeometry.Complement S.completion →
        ASDGeometry.Complement S.completion) (p : ℕ),
      ASDAdjoint.CovariantTensor S.bundle p →ₗ[ℝ]
        ASDAdjoint.CovariantTensor S.bundle p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro side f p
  refine
    { toFun := originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p)
      map_add' := ?_
      map_smul' := ?_ }
  · intro T U
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [original_actual_adjoint_tensor_pullback_full_value,
      Pi.add_apply,ContinuousMultilinearMap.add_apply]
    let C := (originalActualAdjointEndCoefficientLinear S.bundle side q).inverse.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side (f q))
    change C (T (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) +
        U (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) =
      C (T (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) +
        C (U (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)))
    exact map_add C _ _
  · intro c T
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [original_actual_adjoint_tensor_pullback_full_value,
      Pi.smul_apply,ContinuousMultilinearMap.smul_apply]
    let C := (originalActualAdjointEndCoefficientLinear S.bundle side q).inverse.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side (f q))
    change C (c • T (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) =
      c • C (T (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)))
    exact map_smul C c _

/-- An actual metric end isometry preserves the full CFC norm of its
tensor pullback, at every rank and without smoothness of that tensor. -/
theorem same_actual_end_tensor_pullback_preserves_the_original_full_CFC_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (side : Bool) (region : Set P),
      (∀ q, q ∈ region ↔ ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 ×
          ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
      ∀ (f : P → P), MapsTo f region region →
      (∀ q ∈ region, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (q : P), q ∈ region →
        ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
          (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) T q)‖ =
        ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis (T (f q))‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side region hRegion f hMap hMetric p T q hq
  symm
  apply original_actual_CFC_tensor_norm_invariant_under_native_isometry
    S.bundle S.adjoint S.metricData.metric q (f q)
      (mfderiv (𝓡 4) (𝓡 4) f q) (hMetric q hq) (p := p)
      (r := ASDDomains.coefficientDimension) ASDDomains.coefficientBasis
      (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) T q) (T (f q))
  intro v
  have hColorNorm (x : P) (hx : x ∈ region) (b : ASDAdjoint.Fiber S.bundle x) :
      ‖originalActualAdjointEndCoefficient S.bundle side x b‖ = ‖b‖ := by
    obtain ⟨z,hz,_ht,rfl⟩ := (hRegion x).mp hx
    exact original_actual_adjoint_end_coefficient_norm S.bundle side z hz b
  rw [← hColorNorm (f q) (hMap hq),← hColorNorm q hq]
  apply congrArg norm
  obtain ⟨z,hz,_ht,rfl⟩ := (hRegion q).mp hq
  exact (original_actual_adjoint_tensor_pullback_end_coefficient
    S.bundle S.adjoint side f (p := p) T z hz _).symm

/-- A genuine local tensor pullback germ transports every original native
jet norm. The conclusion has no compactness assumption on the whole end
patch and therefore also applies near the regular points of axis patches. -/
theorem same_actual_time_tensor_germ_preserves_every_original_native_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (side : Bool) (region : Set P), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 ×
          ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
      ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = region →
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
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz a ha)) →
      ∀ (p : ℕ) (T0 T1 : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0 →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1 →
      ∀ (q : P), q ∈ region →
      (∀ᶠ x in 𝓝 q, T0 x =
        originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) T1 x) →
      ∀ j : ℕ,
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T0 j q‖ =
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T1 j (f q)‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side region hOpen hRegion a ha f hSource hMap hf hfinv hMetric hTime
    p T0 T1 hT0 hT1 q hq hGerm j
  have hJets := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
    S.bundle S.adjoint S.boundary S.reference hGeom.ends S.nativeAdjoint S.metricData.metric
      side region hOpen hRegion a ha f hSource hf hfinv hMetric hTime
      (p := p) T0 T1 hT0 hT1 q hq hGerm j
  symm
  apply same_original_raw_native_jet_value_transport_preserves_actual_CFC_jet_norm
    S side region hRegion f hMap
      (fun x hx => hMetric x (by simpa only [hSource] using hx)) (p := p) T0 T1 hT0 hT1 q hq j
  intro v
  obtain ⟨z,hz,_ht,hzq⟩ := (hRegion q).mp hq
  have hColor : (originalActualAdjointEndCoefficientLinear S.bundle side q).IsInvertible := by
    obtain ⟨V,hV⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value
      S.bundle side z hz
    rw [← hzq]
    refine ⟨V.toContinuousLinearEquiv,?_⟩
    ext b
    exact congrArg Subtype.val (hV b).symm
  have hValues := original_actual_tensor_pullback_coefficient_at_vectors
    S.bundle S.adjoint side f (p := CovariantSobolev.tensorRank p j)
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T0 hT0 j)
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T1 hT1 j)
      q hColor hJets.self_of_nhds v
      (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) (fun _ => rfl)
  simpa only [AdjointHigherCovariantJets.smoothJetTensor_full_value] using hValues

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankActualTimeLocalNorms

end -- close preserved original ambient noncomputable scope
