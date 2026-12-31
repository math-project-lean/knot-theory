import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPairings

noncomputable section
open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
open scoped Topology ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCorePairings

universe u

/-- Measurability of the intrinsic pairings with the actual native target core
extends to its same L2 closure. The tested field itself need not be measurable. -/
theorem same_actual_target_core_pairings_extend_to_target_closure
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let P := ASDGeometry.Complement S.completion
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    ∀ (r : P → WithLp 2 (J0 × J2)),
      (∀ y : ASDLinearization.TargetSpace μ 1,
        y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 →
        AEStronglyMeasurable (fun q => inner ℝ (r q)
          (WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q))) μ) →
      ∀ y : ASDLinearization.TargetSpace μ 1,
        y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 →
        AEStronglyMeasurable (fun q => inner ℝ (r q)
          (WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q))) μ := by
  intro P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace P := borel P
  intro μ J0 J2 r hcore y hy
  let read := fun z : ASDLinearization.TargetSpace μ 1 =>
    ((WithLp.ofLp z).1 0, (WithLp.ofLp z).2 0)
  have hread : Continuous read := by fun_prop
  have hclosed : IsClosed {z : ASDLinearization.TargetSpace μ 1 |
      AEStronglyMeasurable (fun q => inner ℝ (r q)
        (WithLp.toLp 2 ((WithLp.ofLp z).1 0 q, (WithLp.ofLp z).2 0 q))) μ} := by
    exact (KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPairings.isClosed_L2_pairs_with_aestronglyMeasurable_readout μ
        (fun q (z : J0 × J2) => inner ℝ (r q) (WithLp.toLp 2 z))
        (by intro q; fun_prop)).preimage hread
  exact closure_minimal (fun z hz => hcore z hz) hclosed hy

/-- The contract's exact IY readout recovers all original frame pairings from
actual-core pairings. This supplies the coefficients for the unchanged frame. -/
theorem same_actual_core_pairings_recover_original_target_frame_pairings
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let P := ASDGeometry.Complement S.completion
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let N := EuclideanSpace ℝ (Fin 12)
    let Y := Lp N 2 μ
    let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace μ 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1)
      (IY : Y ≃L[ℝ] TY₁) (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
      (∀ f : Y, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).2 0 q))
        =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (r : P → WithLp 2 (J0 × J2)),
      (∀ y : ASDLinearization.TargetSpace μ 1,
        y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 →
        AEStronglyMeasurable (fun q => inner ℝ (r q)
          (WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q))) μ) →
      ∀ v : N, AEStronglyMeasurable (fun q => inner ℝ (r q) (targetFrame q v)) μ := by
  intro P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace P := borel P
  intro μ N Y J0 J2 TY₁ hTY₁ IY targetFrame hRead r hcore v
  letI : SigmaFinite μ := pro002_same_original_measure_is_sigmaFinite S hGeom
  apply same_field_columns_aestronglyMeasurable_of_all_L2_reads μ
    (fun q w => inner ℝ (r q) (targetFrame q w)) ?_ v
  intro f
  have hf : (IY f : ASDLinearization.TargetSpace μ 1) ∈
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 := by
    rw [← hTY₁]
    exact (IY f).property
  have hr := same_actual_target_core_pairings_extend_to_target_closure S r hcore
    (IY f : ASDLinearization.TargetSpace μ 1) hf
  apply hr.congr
  filter_upwards [hRead f] with q hq
  exact congrArg (fun z => inner ℝ (r q) z) hq

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCorePairings
