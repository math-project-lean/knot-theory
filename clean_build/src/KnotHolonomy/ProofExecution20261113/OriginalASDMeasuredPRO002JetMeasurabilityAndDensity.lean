import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityFromMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompletedBodyAdmissionBoundary
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactAdmissionBoundary
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityFromMeasuredJets
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompletedBodyAdmissionBoundary
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactAdmissionBoundary
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity

universe u v

/-- The V004 hypothesis measures the actual preferred frames of this exact Raw.
The old tensor, connection, metric and weightedJet are unchanged. -/
theorem actual_source_frames_measure_the_same_smooth_weighted_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ), Measurable φ →
      ∀ (p k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        Measurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis φ T k) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro φ hφ p k T hT
  exact OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion.same_original_smooth_covariant_jet_is_measurable_in_the_actual_selected_frames
      S hFrame φ hφ p k T hT

/-- Actual frame measurability closes the old norm-to-vector L2 admission
step for every original compact smooth tensor and every covariant order. -/
theorem actual_source_frames_admit_the_same_compact_smooth_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) →
      MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T k) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k T hT L hL hZero
  have hMeasured :=
    (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame
      (fun _ => 1) measurable_const p k T hT).aestronglyMeasurable (μ := S.measure)
  exact (memLp_norm_iff hMeasured).mp
    (actual_original_compact_native_smooth_jet_norm_memLp S hGeom T hT L hL hZero k)

/-- Every finite higher order has dense image in the same literal low target.
All Source/Target carriers are the unchanged carriers of the given S. -/
theorem actual_source_frames_supply_the_same_literal_target_density
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (m : ℕ) (hm : 1 ≤ m)
      (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (TYm : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (hTYm : (TYm : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m)
      (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (Ym : Type v) [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (IY : Y ≃L[ℝ] TY₁) (IYm : Ym ≃L[ℝ] TYm),
      DenseRange (actualOriginalTargetOrderInclusion S 1 m hm TY₁ TYm hTY₁ hTYm
        Y Ym IY IYm) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  apply same_actual_measured_target_jets_supply_the_literal_dense_inclusion S hGeom
  intro p _ T hT j
  exact (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame
    (fun _ => 1) measurable_const p j T hT).aestronglyMeasurable

/-- The same already constructed iY is dense, using its literal read identity.
No replacement inclusion, target equivalence or selected Raw is introduced. -/
theorem actual_source_frames_make_the_given_literal_inclusion_dense
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (m : ℕ) (hm : 1 ≤ m)
      (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (TYm : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (hTYm : (TYm : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m)
      (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (Ym : Type v) [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (IY : Y ≃L[ℝ] TY₁) (IYm : Ym ≃L[ℝ] TYm) (iY : Ym →L[ℝ] Y),
      (∀ y : Ym, (IY (iY y) : ASDLinearization.TargetSpace S.measure 1) =
        actualOriginalTargetJetRestriction S 1 m hm (IYm y).val) →
      DenseRange iY := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro m hm TY₁ TYm hTY₁ hTYm Y _ _ Ym _ _ IY IYm iY hLiteral
  rw [same_literal_target_read_identifies_the_given_inclusion
    S m hm TY₁ TYm hTY₁ hTYm Y Ym IY IYm iY hLiteral]
  exact actual_source_frames_supply_the_same_literal_target_density
    S hFrame hGeom m hm TY₁ TYm hTY₁ hTYm Y Ym IY IYm

/-- A compact smooth orbifold tensor enters its actual all-rank, all-order
native core. The returned core contains exactly the original tensor. -/
theorem actual_source_frames_admit_the_same_compact_orbifold_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) →
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k, b.val.val = T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k T hT hOrb L hL hZero
  refine ⟨⟨⟨T, hT, ?_⟩, hOrb⟩, rfl⟩
  intro j
  exact actual_source_frames_admit_the_same_compact_smooth_jets
    S hFrame hGeom p j.val T hT L hL hZero

/-- The actual completed-body support may meet the singular surface axis.
Its old all-order admission boundary is now discharged by the same frames. -/
theorem actual_source_frames_admit_the_same_completed_body_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      ∀ τ : ℝ, (∀ q : ASDGeometry.Complement S.completion,
        q.val ∉ originalCompletionCompactBody disk τ → T q = 0) →
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k, b.val.val = T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k T hT hOrb τ hZero
  apply (same_completed_body_tensor_enters_the_original_core_iff_all_its_native_slots_are_measurable
    S hGeom p k T hT hOrb τ hZero).mpr
  intro j
  exact (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame
    (fun _ => 1) measurable_const p j.val T hT).aestronglyMeasurable

/-- A fresh compact rank-one return enters the unchanged InputCore at every
order. This supplies the exact two low-order native values in particular. -/
theorem actual_source_frames_admit_the_same_compact_rank_one_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) →
      ∃ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k, b.val.val = T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k T hT hOrb L hL hZero
  apply (same_compact_rank_one_return_enters_the_original_core_iff_all_its_native_slots_are_measurable
    S hGeom k T hT hOrb L hL hZero).mpr
  intro j
  exact (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame
    (fun _ => 1) measurable_const 1 j.val T hT).aestronglyMeasurable

/-- The admitted compact tensor is returned to the original SourceSet with
every original weightedJet slot; the source space is not replaced. -/
theorem actual_source_frames_supply_the_same_compact_source_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) →
      ∃ x : ASDLinearization.SourceSpace S.measure k,
        x ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k ∧
        ∀ j : Fin (k + 1),
          (fun q => x j q) =ᵐ[S.measure]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k T hT hOrb L hL hZero
  obtain ⟨b, rfl⟩ := actual_source_frames_admit_the_same_compact_rank_one_return
    S hFrame hGeom k T hT hOrb L hL hZero
  refine ⟨ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 k b, ?_, ?_⟩
  · exact subset_closure (Set.mem_range_self b)
  · intro j
    exact (b.val.property.2 j).coeFn_toLp

/-- The same source return also holds for a body support compact in the
ambient completion, including support approaching the surface axis. -/
theorem actual_source_frames_supply_the_same_completed_body_source_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
      ∀ τ : ℝ, (∀ q : ASDGeometry.Complement S.completion,
        q.val ∉ originalCompletionCompactBody disk τ → T q = 0) →
      ∃ x : ASDLinearization.SourceSpace S.measure k,
        x ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k ∧
        ∀ j : Fin (k + 1),
          (fun q => x j q) =ᵐ[S.measure]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k T hT hOrb τ hZero
  apply (same_completed_body_tensor_has_an_exact_original_source_return_iff_it_enters_the_original_core
    S hGeom k T hT hOrb τ hZero).mpr
  exact actual_source_frames_admit_the_same_completed_body_tensor
    S hFrame hGeom 1 k T hT hOrb τ hZero

/-- The published B1486 bounds are invoked on this same Raw and both actual
end regions. Its smooth weight and reciprocal now measure every original jet
in the actual V004 frames, for all regular weights without narrowing them. -/
theorem actual_regular_weights_measure_all_the_same_smooth_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (isR : Bool → Prop)
    (hRegular :
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (endRegion : Bool → Set (ASDGeometry.Complement S.completion)),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      ∀ (p k : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        Measurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          S.weight T k) ∧
        Measurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun q => (S.weight q)⁻¹) T k) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro endRegion hOpen hRegion p k T hT
  obtain ⟨_, _, hw, hwi, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
        S hGeom isR hRegular endRegion hOpen hRegion
  exact ⟨actual_source_frames_measure_the_same_smooth_weighted_jet
      S hFrame S.weight hw.continuous.measurable p k T hT,
    actual_source_frames_measure_the_same_smooth_weighted_jet
      S hFrame (fun q => (S.weight q)⁻¹) hwi.continuous.measurable p k T hT⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
