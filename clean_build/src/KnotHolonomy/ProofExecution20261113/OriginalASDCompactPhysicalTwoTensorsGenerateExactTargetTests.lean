import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology ContDiff Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

open private tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalTwoTensorsGenerateExactTargetTests
universe u

def ExpectedOriginalASDCompactPhysicalTwoTensorsGenerateExactTargetTests : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (_hFrame : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 T →
      ∀ (L : Set P), IsCompact L → (∀ q ∉ L, T q = 0) →
      let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
        tracePart (CovariantSobolev.tangentFrame q)
          (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)
      let F : ASDClosedGraph.TwoForm S.bundle := fun q => antisymmetricPart (T q)
      let sd : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap
      let v0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) tr 0
      let v2 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) sd 0
      (∀ q ∉ L, tr q = 0 ∧ sd q = 0) ∧ Measurable v0 ∧ Measurable v2 ∧
      MemLp v0 2 μ ∧ MemLp v2 2 μ ∧
      ∃ y : ASDLinearization.TargetSpace μ 1,
        y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 ∧
        y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 ∧
        (fun q => (WithLp.ofLp y).1 0 q) =ᵐ[μ] v0 ∧
        (fun q => (WithLp.ofLp y).2 0 q) =ᵐ[μ] v2 ∧
        (∀ᵐ q ∂μ, WithLp.toLp 2 (v0 q, v2 q) ∈ nativeTargetValues S q)

open private nativeHodgeLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

/-- The physical trace and self-dual exterior of the same compact tensor give
the exact two measured rows of an original low target test. -/
theorem the_original_asd_compact_physical_two_tensors_generate_exact_target_tests :
    ExpectedOriginalASDCompactPhysicalTwoTensorsGenerateExactTargetTests.{u} := by
  intro K disk ν omega S hFrame hGeom G P μ T hSmooth hOrb L hCompact hZero tr F sd v0 v2
  let _ : MeasurableSpace P := borel P
  have hSupport (q : P) (hq : q ∉ L) : tr q = 0 ∧ sd q = 0 := by
    have hTq := hZero q hq
    constructor
    · change tracePart (CovariantSobolev.tangentFrame q)
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q) = 0
      rw [hTq]
      apply ContinuousMultilinearMap.ext
      intro v
      simp [tracePart]
    · have hAlt : F q = 0 := by
        change antisymmetricPart (T q) = 0
        rw [hTq]
        apply ContinuousAlternatingMap.ext
        intro v
        simp [antisymmetricPart]
      change ((1 / 2 : ℝ) • (F q + nativeHodgeLinear G S.metricData.metric q
        (ASDAdjoint.Fiber S.bundle q) (F q))).toContinuousMultilinearMap = 0
      rw [hAlt, map_zero, add_zero]
      apply ContinuousMultilinearMap.ext
      intro v
      change (1 / 2 : ℝ) • (0 : ASDAdjoint.Fiber S.bundle q) = 0
      exact smul_zero _
  obtain ⟨hTraceSmooth, _, hSelfDualSmooth, _, _⟩ :=
    OriginalASDRegularSourcePRO002HigherNativeProjectedCoreGeometry.same_original_projected_rank_two_core_has_actual_target_geometry
      S hGeom T hSmooth hOrb
  have hMeas0 : Measurable v0 :=
    OriginalASDMeasuredPRO002JetMeasurabilityAndDensity.actual_source_frames_measure_the_same_smooth_weighted_jet
      S hFrame (fun _ => 1) measurable_const 0 0 tr hTraceSmooth
  have hMeas2 : Measurable v2 :=
    OriginalASDMeasuredPRO002JetMeasurabilityAndDensity.actual_source_frames_measure_the_same_smooth_weighted_jet
      S hFrame (fun _ => 1) measurable_const 2 0 sd hSelfDualSmooth
  have hMem0 : MemLp v0 2 μ :=
    OriginalASDMeasuredPRO002JetMeasurabilityAndDensity.actual_source_frames_admit_the_same_compact_smooth_jets
      S hFrame hGeom 0 0 tr hTraceSmooth L hCompact (fun q hq => (hSupport q hq).1)
  have hMem2 : MemLp v2 2 μ :=
    OriginalASDMeasuredPRO002JetMeasurabilityAndDensity.actual_source_frames_admit_the_same_compact_smooth_jets
      S hFrame hGeom 2 0 sd hSelfDualSmooth L hCompact (fun q hq => (hSupport q hq).2)
  let lowJet (p : ℕ) (w : Lp (CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) p 0) 2 μ) :
      ASDDomains.JetSpace μ p 0 :=
    WithLp.toLp 2 (fun j : Fin 1 =>
      Fin.cases (motive := fun i : Fin 1 => Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p i.val) 2 μ)
        w (fun i => Fin.elim0 i) j)
  let y : ASDLinearization.TargetSpace μ 1 :=
    WithLp.toLp 2 (lowJet 0 (hMem0.toLp v0), lowJet 2 (hMem2.toLp v2))
  have hRead0 : (fun q => (WithLp.ofLp y).1 0 q) =ᵐ[μ] v0 := hMem0.coeFn_toLp
  have hRead2 : (fun q => (WithLp.ofLp y).2 0 q) =ᵐ[μ] v2 := hMem2.coeFn_toLp
  have hOnly (j : Fin (1 - 1 + 1)) : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  have hCore : y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
      S.metricData.metric μ S.reference S.nativeAdjoint 1 :=
    OriginalASDRegularSourcePRO002HigherNativeTargetProjection.same_actual_projected_tensor_jets_enter_the_original_target_core
      S hGeom 1 T hSmooth hOrb y (by
        intro j
        have hj := hOnly j
        subst j
        exact hRead0)
        (by
          intro j
          have hj := hOnly j
          subst j
          exact hRead2)
  have hTarget : y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric μ S.reference S.nativeAdjoint 1 := subset_closure hCore
  have hSelf := original_low_target_has_same_selfdual_zero_row S y hTarget
  have hNative :
      ∀ᵐ q ∂μ, WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q) ∈ nativeTargetValues S q := by
    filter_upwards [hSelf] with q hq
    exact hq
  refine ⟨hSupport, hMeas0, hMeas2, hMem0, hMem2, y, hCore, hTarget, hRead0, hRead2, ?_⟩
  filter_upwards [hRead0, hRead2, hNative] with q h0 h2 hq
  rw [← h0, ← h2]
  exact hq

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalTwoTensorsGenerateExactTargetTests
