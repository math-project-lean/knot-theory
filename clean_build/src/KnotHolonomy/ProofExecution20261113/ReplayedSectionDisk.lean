import KnotHolonomy.ProofExecution20261113.ReplayedSectionDiskGate
import KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEndsIndependent

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 197000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000000

open scoped ENat
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ProofExecution20261113.ReplayedSectionDisk

universe u

theorem all_six_from_original_input :
    ∀ (_I : EndpointIndexContracts.Task0306.Input) (m : ℕ), 2 ≤ m →
      (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
       classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
       Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
       properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤
         properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
       properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤
         geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
       geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) := by
  intro I m hm
  exact
    KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEndsIndependent.all_six_after_the_original_disk_gate.{u}
      I
      KnotHolonomy.ProofExecution20261113.ReplayedSectionDiskGate.same_disk_gate_in_the_main_model
      m hm

end KnotHolonomy.ProofExecution20261113.ReplayedSectionDisk
