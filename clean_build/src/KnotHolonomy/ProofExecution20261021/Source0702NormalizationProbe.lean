import KnotHolonomy.FrozenTasks20261013.AllProperDomain
import Independent0702.NeighborhoodNeatification
import KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers

/-! A small exact normalization-to-SOURCE-receiver interface check.
The canonical frozen module is the only owner of the original Goal.
Independent0702.OriginalGoal and Independent0702.FinalGoal are not imported.
Existing parent proof bodies and actual disk/count definitions are preserved.
-/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261021.Source0702NormalizationProbe
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.IntrinsicImmersedDisk

run_cmd do
  Lean.logInfo "SOURCE0702_PROBE:BEGIN_NOT_PASS"

private theorem exists_collared_same_images (K : Representative)
    (D : IntrinsicProperImmersedDisk K) :
    ∃ G : ImmersedDisk K,
      doubleImages G.map = intrinsicDoubleImages D.map ∧
      positiveDoubleImages G.map = intrinsicPositiveDoubleImages D.map := by
  obtain ⟨N, hN, hNpos⟩ :=
    Independent0702.NeighborhoodNeatification.exists_neat_same_images K D
  obtain ⟨G, hG, hGpos⟩ :=
    KnotHolonomy.Geometry.NeatDiskCollarStraightening.exists_collaredDisk_same_images N
  exact ⟨G, hG.trans hN, hGpos.trans hNpos⟩

theorem canonical_normalization :
    KnotHolonomy.FrozenTasks20261013.AllProperDomain.Goal := by
  intro K D
  obtain ⟨G, _, hG⟩ := exists_collared_same_images K D
  refine ⟨G, ?_⟩
  change (positiveDoubleImages G.map).ncard ≤ (intrinsicPositiveDoubleImages D.map).ncard
  rw [hG]

run_cmd do
  Lean.logInfo "SOURCE0702_PROBE:NORMALIZATION_DECLARED_CONSUMER_BEGIN_NOT_PASS"

theorem source_working_to_proper
    (Γ : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.TargetValue)
    (hworking : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.WorkingDiskCost Γ) :
    KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.AllProperDiskCost Γ :=
  KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.workingToProperGoal
    Γ canonical_normalization hworking

run_cmd do
  Lean.logInfo "SOURCE0702_PROBE:SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.Source0702NormalizationProbe
