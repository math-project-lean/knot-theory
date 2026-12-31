import Pro002V004.OriginalGlobalAndEndReferenceFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import Lean

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 2757--2847; declarations and proofs below are unchanged. -/
noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/- This additional parent helper closes a whole finite smooth native jet
sequence in one fixed physical chart, preserving every Green identity and
the literal restricted CFC norm limit. Its proof is again parametric in
tensor degree. It contains no scalar-specific evaluation at the empty
vector tuple. The same finite, named-argument transformation is used, and
the entire candidate is checked by the ordinary kernel. This file must
  import the actual preserved aggregate provider, not a duplicate standalone
source module. -/

open private tensorDegreeConstants namedDegreeArguments TransformState TransformState.mk TransformState.hits transformDegree from
  Pro002V004.OriginalGlobalAndEndReferenceFoundation
open private smooth_jet_completion_in_one_chart from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankSmoothJetCompletion
open Lean Elab Command Meta

private def additionalTensorDegreeConstants : Array Name := #[
    ``KnotHolonomy.FullContracts20261013.ASDAdjoint.CovariantTensor,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.coefficientDimension,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.JetIndex,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.JetValue,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.tensorRank,
    ``KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor.firstTensor,
    ``KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets.smoothJetTensor,
    ``KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets.smoothJetTensor_smooth,
    ``KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets.smoothJetTensor_succ,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen.chartAdjoint,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen.chartAdjoint_smooth_compact_support,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen.firstTensor_chart_weighted_green,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.chartDomain,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.chartDomain._proof_1,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.chartDomain._proof_2,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.localReadout,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.localReadout_smooth,
    ``KnotHolonomy.ProofExecution20261113.TensorHSReadout.Index]

run_cmd liftTermElabM do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "All-rank smooth native jet completion requires ordinary kernel checking"
  let mut positions : Std.HashMap Name (Array Nat) := {}
  for name in tensorDegreeConstants ++ additionalTensorDegreeConstants do
    let info ← getConstInfo name
    let slots := namedDegreeArguments info.type
    unless slots.isEmpty do
      positions := positions.insert name slots
      logInfo m!"V004_SMOOTH_NATIVE_DEGREE_ARGUMENTS {name} {slots}"
  let parent := ``smooth_jet_completion_in_one_chart
  let destination :=
    `KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankSmoothJetCompletion.same_original_all_rank_smooth_jets_close_in_the_same_native_chart
  let .thmInfo original ← getConstInfo parent
    | throwError "The preserved parent helper must be an original theorem"
  let (type,value,stats) ← withLocalDeclD `degree (mkConst ``Nat) fun degree => do
    let (type,first) := (transformDegree degree positions {} original.type).run (TransformState.mk {} {} {})
    let (value,stats) := (transformDegree degree positions {} original.value).run first
    let closedType ← mkForallFVars #[degree] type
    let closedValue ← mkLambdaFVars #[degree] value
    return (closedType,closedValue,stats)
  if type.hasLooseBVars || value.hasLooseBVars || type.hasFVar || value.hasFVar ||
      type.hasMVar || value.hasMVar then
    throwError "The all-rank candidate retained a free variable or metavariable"
  if (TransformState.hits stats).isEmpty then
    throwError "The parent did not use a named tensor-degree argument"
  logInfo m!"V004_ALL_RANK_SMOOTH_NATIVE_PARENT {parent}"
  for (name,count) in (TransformState.hits stats).toList do
    logInfo m!"V004_ALL_RANK_SMOOTH_NATIVE_REPLACEMENTS {name} {count}"
  withOptions (fun o => ((o.setBool `pp.universes true).set `pp.maxDepth (10000 : Nat)).set `pp.maxSteps (2000000 : Nat)) do
    logInfo m!"V004_ALL_RANK_SMOOTH_NATIVE_TYPE_BEGIN\n{← ppExpr type}\nV004_ALL_RANK_SMOOTH_NATIVE_TYPE_END"
  addDecl <| .thmDecl {
    name := destination
    levelParams := original.levelParams
    type := type
    value := value }
  let .thmInfo checked ← getConstInfo destination
    | throwError "The completed result was not installed as a theorem"
  unless checked.type == type && checked.value == value &&
      checked.levelParams == original.levelParams do
    throwError "The checked declaration differs from the exact expected candidate"
  logInfo m!"V004_ALL_RANK_SMOOTH_NATIVE_KERNEL_CHECKED {destination}"

#print axioms same_original_all_rank_smooth_jets_close_in_the_same_native_chart

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankSmoothJetCompletion

end -- close preserved original ambient noncomputable scope
