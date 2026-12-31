import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission

noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
open scoped Topology ContDiff ENNReal Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompletedBodyAdmissionBoundary
universe u

/-- For support in the actual completed compact body, including possible
contact with the surface axis, the original jet has finite L2 norm already.
The exact remaining L2 condition is measurability of that same jet value. -/
theorem same_completed_body_native_jet_is_L2_iff_its_actual_value_is_measurable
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
      ∀ j : ℕ,
      MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) 2 S.measure ↔
      AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p T hT hOrb τ hZero j
  constructor
  · exact MemLp.aestronglyMeasurable
  · intro hm
    exact (memLp_norm_iff hm).mp
      (same_completed_body_support_makes_all_original_smooth_orbifold_jet_norms_L2
        S hGeom p T hT hOrb τ hZero j)

/-- The exact original all-rank, all-order core admission boundary on the
completed compact body. No measurability hypothesis is supplied by the result. -/
theorem same_completed_body_tensor_enters_the_original_core_iff_all_its_native_slots_are_measurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
      ((∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k, b.val.val = T) ↔
      ∀ j : Fin (k + 1),
        AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val) S.measure) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k T hT hOrb τ hZero
  constructor
  · rintro ⟨b,rfl⟩ j
    exact (b.val.property.2 j).aestronglyMeasurable
  · intro hm
    refine ⟨⟨⟨T,hT,?_⟩,hOrb⟩,rfl⟩
    intro j
    exact (same_completed_body_native_jet_is_L2_iff_its_actual_value_is_measurable
      S hGeom p T hT hOrb τ hZero j.val).mpr (hm j)

/-- The actual rank-one completed-source return with every literal native
slot is equivalent to admission of the same tensor into the original
InputCore. The support may meet the surface axis in the ambient completion. -/
theorem same_completed_body_tensor_has_an_exact_original_source_return_iff_it_enters_the_original_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
      ((∃ x : ASDLinearization.SourceSpace S.measure k,
          x ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k ∧
          ∀ j : Fin (k + 1),
            (fun q => x j q) =ᵐ[S.measure]
              CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val) ↔
        ∃ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k, b.val.val = T) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k T hT hOrb τ hZero
  constructor
  · rintro ⟨x, _, hValue⟩
    apply (same_completed_body_tensor_enters_the_original_core_iff_all_its_native_slots_are_measurable
      S hGeom 1 k T hT hOrb τ hZero).mpr
    intro j
    exact (Lp.aestronglyMeasurable (x j)).congr (hValue j)
  · rintro ⟨b, rfl⟩
    refine ⟨ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k b, ?_, ?_⟩
    · exact subset_closure (Set.mem_range_self b)
    · intro j
      exact (b.val.property.2 j).coeFn_toLp

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompletedBodyAdmissionBoundary
