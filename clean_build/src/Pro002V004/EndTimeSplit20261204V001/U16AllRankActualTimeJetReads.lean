import Pro002V004.EndTimeSplit20261204V001.U11AllRankNativePointTimeRead

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 3216--3307; declarations and proofs below are unchanged. -/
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
open OriginalASDDataToCoulombQuotient
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankActualTimeJetReads
universe u

/-- Every literal original native jet of an actual smooth tensor germ is
read by the same complete point time map. This retains the vector itself,
so subtraction of two approximants uses one fixed linear isometry. -/
theorem same_actual_time_tensor_germ_has_its_literal_native_jet_read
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
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T0 j q =
        sameActualNativePointTimeRead S side f (CovariantSobolev.tensorRank p j) q
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T1 j (f q)) := by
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
  have hRead0 := congrFun
    (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
        (p := p) T0 hT0 j) q
  have hRead1 := congrFun
    (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
        (p := p) T1 hT1 j) (f q)
  rw [← hRead0,← hRead1]
  rw [hJets.self_of_nhds]
  exact (same_actual_native_point_time_read_has_its_literal_tensor_value
    S side f (CovariantSobolev.tensorRank p j)
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T1 hT1 j) q).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankActualTimeJetReads
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
