import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeDescent
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn

universe u

/-- The raw tensor read used in the original native descent is exactly the
same smooth off-axis cover read. No new frame or source space is selected. -/
theorem same_smooth_native_tensor_has_its_smooth_original_raw_cover_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ContDiffOn ℝ ∞ (actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p T)
        (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p T hT
  apply (original_actual_off_axis_cover_tensor_is_smooth
    S.bundle S.adjoint hν (S.atlas.charts s) p T hT).congr
  intro z hz
  apply ContinuousMultilinearMap.ext
  intro v
  rw [actual_original_native_tensor_raw_cover_read_apply S.bundle (S.atlas.charts s) p T
    ⟨z,hz⟩ v, original_actual_off_axis_cover_tensor_full_value S.bundle S.adjoint
      (S.atlas.charts s) p T ⟨z,hz⟩ v]

/-- Compact support in the actual complement makes the original cover read
zero near the singular surface, so the same smooth tensor extends in every
original atlas chart. -/
theorem same_compact_smooth_native_tensor_is_smooth_in_the_original_orbifold_atlas
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsCompact L →
      (∀ q ∉ L, T q = 0) → ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T hT L hL hZero s
  exact actual_original_native_tensor_orbifold_smooth_from_compact_raw_read
    S.bundle (S.atlas.charts s) p T L hL hZero
      (same_smooth_native_tensor_has_its_smooth_original_raw_cover_read S hν s p T hT)

/-- Actual frame measurability and compact support now supply the entire
original core admission, at every native tensor rank and order. -/
theorem actual_source_frames_return_every_same_compact_smooth_native_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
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
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k, b.val.val = T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k T hT L hL hZero
  exact actual_source_frames_admit_the_same_compact_orbifold_tensor S hFrame hGeom p k T hT
    (same_compact_smooth_native_tensor_is_smooth_in_the_original_orbifold_atlas
      S hν p T hT L hL hZero) L hL hZero

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
