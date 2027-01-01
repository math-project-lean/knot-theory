import K036OutgoingScalarPoint
import P043TargetScalarAddition
import P043TargetScalarAction

set_option linter.unusedSectionVars false

/- The original cap-field public declarations and every original guard
are retained here before the unchanged whole-target body. Fixed ordinary
scalar suppliers are imported through P043TargetCapFieldLinearity. -/

/-! Preserved helper module: P043RotationCapTargetLinearity. -/
section P043N04CompactTargetAssemblyPart1


/-! Linearity of both literal physical cap SOURCE producers. The outgoing
restriction inverse and finite quotient inverse keep the same native values. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
/- The public constants must retain the complete original nineteen-input
scalar laws. This inspects stored types and values; it does not build proofs or
change goals. Only ordinary head beta reduction views congrArg evaluation. -/
set_option maxHeartbeats 3600000 in
def checkScalarOriginal (entries : Array (Lean.Name × Lean.Name × Bool)) :
    Lean.Elab.Command.CommandElabM Unit := do
  let mut records : Array Lean.Json := #[]
  for (privateName, publicName, isSmul) in entries do
    let privateInfo ← Lean.getConstInfo privateName
    let publicInfo ← Lean.getConstInfo publicName
    let publicValue ← match publicInfo with
      | .thmInfo data => pure data.value
      | _ => throwError "Original target scalar API must remain an ordinary theorem"
    let normalizeUniverseLevels : Lean.Expr → Lean.Expr :=
      Lean.Expr.replace fun expression => match expression with
        | .sort level =>
          let normalized := level.normalize
          if normalized == level then none else some (.sort normalized)
        | .const name levels =>
          let normalized := levels.map Lean.Level.normalize
          if normalized == levels then none else some (.const name normalized)
        | _ => none
    let rawTypesEqual := publicInfo.type == privateInfo.type
    unless (rawTypesEqual || normalizeUniverseLevels publicInfo.type ==
        normalizeUniverseLevels privateInfo.type) &&
        publicInfo.levelParams == privateInfo.levelParams do
      throwError "Original target scalar API changed the whole private type or universes"
    unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
        (privateInfo.levelParams.map Lean.Level.param) do
      throwError "Original target scalar theorem is not the exact unapplied private proof"
    let expectedNames : Array String :=
      #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w",
        "D26", "delta", "mu", "pos", "hR"] ++
        (if isSmul then #["c", "s", "q", "z"] else #["s", "t", "q", "z"])
    let mut rest := publicInfo.type
    let mut binders : Array Lean.Json := #[]
    for idx in [:expectedNames.size] do
      let .forallE name domain body bi := rest.consumeMData
        | throwError "Original target scalar API lost an original binder"
      if idx == 3 then
        unless bi == Lean.BinderInfo.instImplicit &&
            domain.getAppFn.isConstOf ``NeZero &&
            domain.getAppArgs.back!.consumeMData == Lean.Expr.bvar 0 do
          throwError "Original target scalar API changed its NeZero n instance binder"
      else
        unless name == Lean.Name.mkSimple expectedNames[idx]! &&
            bi == Lean.BinderInfo.default do
          throwError "Original target scalar API changed binder name, order or kind"
      binders := binders.push (Lean.Json.mkObj [
        ("name", Lean.toJson name.toString),
        ("binder_info", Lean.toJson (reprStr bi)),
        ("domain_hash", Lean.toJson (toString domain.hash))])
      rest := body
    let equation := rest.consumeMData
    let equationArguments := equation.getAppArgs
    unless equation.getAppFn.isConstOf ``Eq && equationArguments.size == 3 do
      throwError "Original target scalar API lost its complete equality"
    let scalarInput : Lean.Expr → Option Lean.Expr := fun expression => Id.run do
      let value := expression.consumeMData.headBeta.consumeMData
      let args := value.getAppArgs
      if !value.getAppFn.isConstOf ``P037OriginalSourceSections.SourceSectionShape.scalar ||
          args.size != 9 then
        return none
      if args[7]!.consumeMData != Lean.Expr.bvar 1 ||
          args[8]!.consumeMData != Lean.Expr.bvar 0 then
        return none
      let source := args[6]!.consumeMData.headBeta.consumeMData
      let sourceArgs := source.getAppArgs
      if !source.getAppFn.isConstOf ``P043RotationOutgoingPhysicalTargetSource.sourceSection ||
          sourceArgs.size != 16 then
        return none
      for idx in [:15] do
        if sourceArgs[idx]!.consumeMData != Lean.Expr.bvar (18 - idx) then
          return none
      return some sourceArgs[15]!.consumeMData
    let some inputOperation := scalarInput equationArguments[1]!
      | throwError "Original scalar left endpoint changed source, geometry, weights, q or z"
    let inputOperation := inputOperation.consumeMData.headBeta.consumeMData
    let inputArgs := inputOperation.getAppArgs
    let outputOperation := equationArguments[2]!.consumeMData.headBeta.consumeMData
    let outputArgs := outputOperation.getAppArgs
    unless inputArgs.size == 6 && outputArgs.size == 6 do
      throwError "Original scalar input or output operation changed its six arguments"
    if isSmul then
      unless inputOperation.getAppFn.isConstOf ``HSMul.hSMul &&
          outputOperation.getAppFn.isConstOf ``HSMul.hSMul &&
          inputArgs[4]!.consumeMData == Lean.Expr.bvar 3 &&
          inputArgs[5]!.consumeMData == Lean.Expr.bvar 2 &&
          outputArgs[4]!.consumeMData == Lean.Expr.bvar 3 do
        throwError "Original scalar action changed its c/s operand order"
      unless scalarInput outputArgs[5]! == some (Lean.Expr.bvar 2) do
        throwError "Original scalar action changed its literal source endpoint"
    else
      unless inputOperation.getAppFn.isConstOf ``HAdd.hAdd &&
          outputOperation.getAppFn.isConstOf ``HAdd.hAdd &&
          inputArgs[4]!.consumeMData == Lean.Expr.bvar 3 &&
          inputArgs[5]!.consumeMData == Lean.Expr.bvar 2 do
        throwError "Original scalar addition changed its s/t operand order"
      unless scalarInput outputArgs[4]! == some (Lean.Expr.bvar 3) &&
          scalarInput outputArgs[5]! == some (Lean.Expr.bvar 2) do
        throwError "Original scalar addition changed either literal source endpoint"
    records := records.push (Lean.Json.mkObj [
      ("public_name", Lean.toJson publicInfo.name.toString),
      ("private_name", Lean.toJson privateInfo.name.toString),
      ("public_value_is_exact_unapplied_private_constant", Lean.toJson true),
      ("whole_type_raw_equal", Lean.toJson rawTypesEqual),
      ("whole_type_equal_after_only_standard_universe_normalization", Lean.toJson true),
      ("universe_parameters_equal", Lean.toJson true),
      ("original_binder_count", Lean.toJson expectedNames.size),
      ("original_binders", Lean.Json.arr binders),
      ("same_fifteen_geometry_weight_source_arguments", Lean.toJson true),
      ("literal_source_scalar_q_z_and_operand_order", Lean.toJson true),
      ("input_dictionary_hash", Lean.toJson (toString inputArgs[3]!.hash)),
      ("output_dictionary_hash", Lean.toJson (toString outputArgs[3]!.hash)),
      ("literal_full_type_readbacks_and_actual_consumers_still_required", Lean.toJson true)])
  pure ()

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity

end
end P043N04CompactTargetAssemblyPart1
