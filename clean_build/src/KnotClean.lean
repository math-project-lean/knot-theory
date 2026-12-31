import KnotHolonomy.ProofExecution20261113.ReplayedSectionComplete
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Elab.Command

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

universe u

example :
    ∀ (m : ℕ), 2 ≤ m →
      (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
       classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
       Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
       properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤
         properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
       properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤
         geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
       geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) :=
  @KnotHolonomy.ProofExecution20261113.ReplayedSectionComplete.all_six.{u}

-- The public statement is checked in full at an arbitrary universe.
-- The proof value and the disk receiver must reference their actual inputs.
open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let env ← getEnv
    let opts ← getOptions
    unless env.header.trustLevel == 0 && !(opts.getBool `debug.skipKernelTC false) &&
      !(opts.getBool `Elab.async true) do
      throwError "kernel checking must be synchronous with trust level zero"
    let finalName := `KnotHolonomy.ProofExecution20261113.ReplayedSectionComplete.all_six
    let disk := `KnotHolonomy.ProofExecution20261113.ReplayedSectionDisk.all_six_from_original_input
    let gate := `KnotHolonomy.ProofExecution20261113.ReplayedSectionDiskGate.same_disk_gate_in_the_main_model
    let proofUses := fun (owner : Name) (parents : List Name) => do
      let some (.thmInfo th) := env.find? owner | throwError "expected theorem {owner}"
      let refs := th.value.getUsedConstantsAsSet
      for parent in parents do
        unless refs.contains parent do throwError "missing proof input {owner} -> {parent}"
    proofUses finalName [
      disk,
      `KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue.actualGaussFour_goal,
      `KnotHolonomy.ProofExecution20261020.Task0303FinalPairing.actualSeifertPairing,
      `KnotHolonomy.ContractRevision20261027.NativeActualOriginalExceptionalPairingOutput.actualOriginalExceptionalPairingOutput]
    proofUses disk [
      `KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEndsIndependent.all_six_after_the_original_disk_gate,
      gate]
    proofUses gate [
      `KnotHolonomy.ProofExecution20261113.OriginalTheClosedPhysicalGraphCarriesTheSectionIndexIndependent.same_disk_gate]
    let some (.thmInfo fin) := env.find? finalName | throwError "missing final theorem"
    unless fin.levelParams == [`u] do throwError "unexpected final universe parameters"
    let axs ← Lean.collectAxioms finalName
    let expected : Array Name := #[`propext, `Classical.choice, `Quot.sound]
    unless axs.size == expected.size && expected.all (fun n => axs.contains n) do
      throwError "unexpected axioms {axs}"
    logInfo m!"SIX_CHECKED kernel trust=0, direct inputs checked, recursive axioms {axs}"

#print axioms KnotHolonomy.ProofExecution20261113.ReplayedSectionComplete.all_six
