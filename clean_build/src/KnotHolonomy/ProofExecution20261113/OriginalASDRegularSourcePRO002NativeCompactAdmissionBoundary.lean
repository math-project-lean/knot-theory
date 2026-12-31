import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets

noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff ENNReal Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactAdmissionBoundary
universe u

/-- For the same compact smooth physical tensor, the exact old native jet has
finite L2 norm already. Its remaining L2 condition is precisely measurability
of that old value, not measurability of a replacement frame read. -/
theorem same_compact_smooth_native_jet_is_L2_iff_its_actual_value_is_measurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) → ∀ j : ℕ,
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
  intro p T hT L hL hzero j
  constructor
  · exact MemLp.aestronglyMeasurable
  · intro hm
    have hn := actual_original_compact_native_smooth_jet_norm_memLp S hGeom T hT L hL hzero j
    apply hn.congr_norm hm
    exact Eventually.of_forall fun q => Real.norm_of_nonneg (norm_nonneg _)

/-- The exact admission boundary for a fresh compact rank-one physical return:
every required original jet must be measurable. This equivalence introduces no
new SOURCE hypothesis and does not claim that the right-hand side is supplied. -/
theorem same_compact_rank_one_return_enters_the_original_core_iff_all_its_native_slots_are_measurable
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
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) →
      ((∃ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k, b.val.val = T) ↔
      ∀ j : Fin (k + 1),
        AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val) S.measure) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k T hT hOrb L hL hzero
  constructor
  · rintro ⟨b,rfl⟩ j
    exact (b.val.property.2 j).aestronglyMeasurable
  · intro hm
    refine ⟨⟨⟨T,hT,?_⟩,hOrb⟩,rfl⟩
    intro j
    exact (same_compact_smooth_native_jet_is_L2_iff_its_actual_value_is_measurable
      S hGeom T hT L hL hzero j.val).mpr (hm j)


/-- At the low source order, the fresh return has exactly two remaining native
value conditions: its original rank-one value and its original first jet.
This is an equivalence, not a supplier of those measurability conditions. -/
theorem same_compact_rank_one_return_enters_the_original_order_one_core_iff_its_two_native_values_are_measurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) →
      ((∃ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1, b.val.val = T) ↔
      AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0) S.measure ∧
      AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 1) S.measure) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro T hT hOrb L hL hzero
  rw [same_compact_rank_one_return_enters_the_original_core_iff_all_its_native_slots_are_measurable
    S hGeom 1 T hT hOrb L hL hzero]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0,h1⟩ j
    fin_cases j
    · exact h0
    · exact h1

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactAdmissionBoundary
