import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherSupportGeometry
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDRegularSourcePRO002HigherFullSupportConditional
open OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
universe u v

/-- Every actual native jet norm of an orbifold smooth tensor supported in
one original completed compact body is L2. This includes the surface axis
in the ambient support and requires no preferred-frame measurability. -/
theorem same_completed_body_support_makes_all_original_smooth_orbifold_jet_norms_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      ∀ τ : ℝ, (∀ q : ASDGeometry.Complement S.completion,
        q.val ∉ originalCompletionCompactBody disk τ → T q = 0) →
      ∀ j : ℕ, MemLp (fun q =>
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q‖) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro p T hT hOrb τ hZero j
  let B : Set (ASDGeometry.Complement S.completion) :=
    Subtype.val ⁻¹' originalCompletionCompactBody disk τ
  have hB : IsClosed B :=
    (original_completion_compact_body_isCompact disk τ).isClosed.preimage continuous_subtype_val
  have hFinite := OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body S hGeom τ
  obtain ⟨D,hD,hBound⟩ := OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
      S hGeom p T hT hOrb τ j
  have hMajor : MemLp (B.indicator (fun _ => D)) 2 S.measure :=
    memLp_indicator_const 2 hB.measurableSet D (Or.inr (ne_of_lt hFinite))
  have hContinuous := actual_original_native_smooth_jet_norm_continuous S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint ASDDomains.coefficientBasis T hT j
  apply hMajor.mono hContinuous.aestronglyMeasurable
  apply Eventually.of_forall
  intro q
  by_cases hq : q ∈ B
  · simpa only [Set.indicator_of_mem hq,norm_norm,Real.norm_of_nonneg hD.le] using
      (hBound q hq).1
  · rw [Set.indicator_of_notMem hq, norm_zero]
    rw [actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      T B hB hZero j q hq, norm_zero, norm_zero]

/-- Full actual source support admits the same orbifold smooth tensor with
support in an original completed compact body at every rank and order, with
all literal restrictions preserved. No deletion of the axis is imposed. -/
theorem same_full_actual_source_support_admits_consistent_completed_body_native_cores
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m : ℕ), S.measure (actualSourceCoreCommonZeroSet S m) = 0 →
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
        ∀ τ : ℝ, (∀ q : ASDGeometry.Complement S.completion,
          q.val ∉ originalCompletionCompactBody disk τ → T q = 0) →
        ∃ (cores : ∀ k : ℕ, ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k),
          (∀ k, (cores k).val.val = T) ∧
          ∀ (j k : ℕ) (hjk : j ≤ k),
            actualOriginalCoreRestriction S p j k hjk (cores k) = cores j ∧
            actualOriginalJetRestriction S p j k hjk
              (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k (cores k)) =
              ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p j (cores j) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m hNull p T hT hOrb τ hZero
  have hMeasured := same_full_actual_source_support_measures_all_original_smooth_jets
    S hGeom TY hTY IY targetFrame hRead m hNull p T hT
  have hLp (j : ℕ) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) 2 S.measure :=
    (memLp_norm_iff (hMeasured j)).mp
      (same_completed_body_support_makes_all_original_smooth_orbifold_jet_norms_L2
        S hGeom p T hT hOrb τ hZero j)
  let cores : ∀ k : ℕ, ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k :=
    fun k => ⟨⟨T,hT,fun j => hLp j.val⟩,hOrb⟩
  refine ⟨cores,fun _ => rfl,?_⟩
  intro j k hjk
  have hCore : actualOriginalCoreRestriction S p j k hjk (cores k) = cores j := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  refine ⟨hCore,?_⟩
  rw [actual_original_core_restriction_jet_value,hCore]

/-- A genuine low right parametrix supplies the previous all-order native
admission for original completed-body smooth orbifold tensors. The original
support may meet the surface axis. The initial right parametrix and high-jet
convergence of arbitrary weak solutions remain separate obligations. -/
theorem same_genuine_right_parametrix_admits_original_completed_body_tensors_at_all_orders
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT)).1 0 q, (WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (P₀ Q C : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 S.weight a SX TY
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) →
      Q - P₀ = C →
      IsCompactOperator (C : X → Y) →
      ∀ (R : Y →L[ℝ] X),
        IsCompactOperator ((ContinuousLinearMap.id ℝ Y - Q.comp R) : Y → Y) →
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
        ∀ τ : ℝ, (∀ q : ASDGeometry.Complement S.completion,
          q.val ∉ originalCompletionCompactBody disk τ → T q = 0) →
        ∃ (cores : ∀ k : ℕ, ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k),
          (∀ k, (cores k).val.val = T) ∧
          ∀ (j k : ℕ) (hjk : j ≤ k),
            actualOriginalCoreRestriction S p j k hjk (cores k) = cores j ∧
            actualOriginalJetRestriction S p j k hjk
              (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k (cores k)) =
              ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p j (cores j) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro μ XT YT Y isR hRegular endRegion hOpen hRegion SX TY hSX hTY X _ _
    IX IY targetFrame hRead a P₀ Q C hP₀ hDifference hC R hDR
    p T hT hOrb τ hZero
  have hNull := same_genuine_right_parametrix_forces_full_actual_source_support S hGeom
    isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a P₀ Q C hP₀ hDifference hC R hDR
  exact same_full_actual_source_support_admits_consistent_completed_body_native_cores
    S hGeom TY hTY IY targetFrame hRead 1 hNull p T hT hOrb τ hZero

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
