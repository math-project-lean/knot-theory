import P043RotationIncomingTensor
import P043IncomingPhysicalChannel
import P043AlternatingTwoProjection
import P043RotationHodgePostcompose
import P043RotationIncomingSourceMetric
import P043RotationOutgoingCapSource
import P043RotationNativeAlternation
import P043RotationOutgoingPhysicalSource
import P037OutgoingPairedMetric
import P043N04CapTargetPrefixAssembly
import P043RotationCompactOriginalLinearitySupport

set_option linter.unusedSectionVars false
set_option maxErrors 1

/-! N04 physical cap-target assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/


namespace P043CapDiagnosticObserver
open Lean Elab Command
syntax (name := p043CapObserve) "p043_cap_observe " str command : command
@[command_elab p043CapObserve]
def elabObserver : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  try
    elabCommand stx[2]
  finally
    let st : Lean.Elab.Command.State ← get
    let mut rows : Array Lean.Json := #[]
    let mut errors : Nat := 0
    let mut warnings : Nat := 0
    for msg in st.messages.toList do
      if msg.severity == .error then
        errors := errors + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "error"),
          ("text", Lean.toJson (← msg.toString))])
      else if msg.severity == .warning then
        warnings := warnings + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "warning"),
          ("text", Lean.toJson (← msg.toString))])
    pure ()
end P043CapDiagnosticObserver

namespace P043CapTwoSlotsWholeType
open Lean Meta Elab Term in
elab "p043_cap_two_slots_whole_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const _ _ := value.consumeMData
    | throwError "Whole cap slots type requires an unapplied constant"
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar then throwError "Unresolved cap slots metavariables"
  return type
end P043CapTwoSlotsWholeType


#print axioms P043CapDiagnosticObserver.elabObserver

/-! Preserved helper module: P043RotationOutgoingPhysicalTargetSource. -/
section P043N04CapTargetAssemblyPart5


/-! The actual physical outgoing channel core supplies its full original
outgoing SOURCE section. Signed covariance is derived from the finite
quotient core and the proved restriction inverse; it is not an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG26CanonicalFibre
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates P043RotationOutgoingPhysicalSource
open P043RotationOutgoingCapSource NativeTargetJets

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor (p043_linear_original_B% w)
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor (p043_linear_original_B% w) hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor (p043_linear_original_B% w) hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn (p043_linear_original_B% w)
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor (p043_linear_original_B% w) hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor (p043_linear_original_B% w) hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor (p043_linear_original_B% w) hS
variable (delta mu : ℝ)
local notation "Chan" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor (p043_linear_original_B% w) D26 delta mu

def orderedTwo (s : (Chan).TargetCore) :
    QuotientCapCore x d n S hS hAb anchor hn w D26 2 :=
  alternatingCoreToOrdered (Chan).alternating2 ((Chan).ordered 2) s.2.val

def oldTwo (s : (Chan).TargetCore) : CapCore x d n S hS hAb anchor hn w 2 :=
  oldCore x d n S hS hAb anchor hn w D26
    (orderedTwo x d n S hS hAb anchor hn w D26 delta mu s)

theorem oldTwo_alternating (s : (Chan).TargetCore) :
    P043RotationOutgoingTargetSource.IsAlternating x d n S hS hAb anchor hn w
      (oldTwo x d n S hS hAb anchor hn w D26 delta mu s) := by
  letI := CS
  intro i z hz v j k hv hjk
  let p := P043RotationRestrictedCore.pointIndex (𝓡 4) C i z hz
  have hp : z∈(Cs p).target :=
    P043RotationRestrictedCore.pointIndex_target (𝓡 4) C G zeroLaw addLaw orbitLaw i z hz
  have he := P043RotationRestrictedCore.lift_read x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G D
      (orderedTwo x d n S hS hAb anchor hn w D26 delta mu s)).val p z hp
  have he' := congrArg (fun T : NativeOrdered 4 2 (InitialFibre x d S hS hAb anchor)=>T v) he
  change (oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val i z v =
    s.2.val.val p z v at he'
  rw [he']
  exact (s.2.val.val p z).map_eq_zero_of_eq v hv hjk

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)

section P043OutgoingTargetSourceSectionBudget
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
-- CP355 staged alternative: construct the exact original parent application without
-- an expected result type, then infer its complete type under normal definition checking.
open Lean Meta Elab Term in
elab "p043_cap_original_source_value% " scalarTerm:term:max " , " twoTerm:term:max
    " , " posTerm:term:max " , " hRTerm:term:max : term => do
  let scalarInputValue ← instantiateMVars (← elabTerm scalarTerm none)
  let c2Value ← instantiateMVars (← elabTerm twoTerm none)
  let posValue ← elabTerm posTerm none
  let hRValue ← elabTerm hRTerm none
  synthesizeSyntheticMVarsNoPostponing
  let posValue ← instantiateMVars posValue
  let hRValue ← instantiateMVars hRValue
  let scalarInputValue ← instantiateMVars scalarInputValue
  let c2Value ← instantiateMVars c2Value
  let sectionName : Lean.Name :=
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSection
  let oldTwoArgs := c2Value.consumeMData.getAppArgs
  let .const actualOldTwoName levels := c2Value.consumeMData.getAppFn |
    Lean.throwError "P043 outgoing target Expr: two core is not a constant application"
  let coreName : Lean.Name :=
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.oldCore
  let signedName : Lean.Name :=
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.oldCore_signed
  let oldTwoName : Lean.Name :=
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.oldTwo
  let orderedTwoName : Lean.Name :=
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.orderedTwo
  let parentName : Lean.Name :=
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTargetSource.sourceSection
  unless actualOldTwoName == oldTwoName && oldTwoArgs.size == 14 do
    Lean.throwError "P043 outgoing target Expr: wrong original oldTwo name or arity"
  if scalarInputValue.hasMVar || c2Value.hasMVar then
    Lean.throwError "P043 outgoing target Expr: unresolved original metavariable"
  let coreInfo ← Lean.getConstInfo coreName
  let signedInfo ← Lean.getConstInfo signedName
  let oldTwoInfo ← Lean.getConstInfo oldTwoName
  let orderedTwoInfo ← Lean.getConstInfo orderedTwoName
  let parentInfo ← Lean.getConstInfo parentName
  for info in [coreInfo, oldTwoInfo, orderedTwoInfo, parentInfo] do
    match info with
    | .defnInfo _ => pure ()
    | _ => Lean.throwError "P043 outgoing target Expr: expected an existing definition"
  match signedInfo with
  | .thmInfo _ => pure ()
  | _ => Lean.throwError "P043 outgoing target Expr: oldCore_signed is not the existing theorem"
  unless levels.length == 1 do
    Lean.throwError "P043 outgoing target Expr: unexpected original universe arity"
  for info in [coreInfo, signedInfo, oldTwoInfo, orderedTwoInfo, parentInfo] do
    unless info.levelParams.length == 1 do
      Lean.throwError "P043 outgoing target Expr: unexpected constant universe arity"
  let checkTelescope (info : Lean.ConstantInfo) (names : Array String)
      (rankBinder : Bool) : Lean.MetaM Unit := do
    let mut rest := info.type
    for idx in List.range names.size do
      let .forallE name domain body bi := rest.consumeMData |
        Lean.throwError "P043 outgoing target Expr: missing original telescope binder"
      let expectedBi : Lean.BinderInfo := if idx == 3 then .instImplicit
        else if rankBinder && idx == 11 then .implicit else .default
      unless bi == expectedBi do
        Lean.throwError "P043 outgoing target Expr: original binder kind differs"
      if idx != 3 then
        unless name == Lean.Name.mkSimple (names[idx]!) do
          Lean.throwError "P043 outgoing target Expr: original binder name or order differs"
      else
        let view := domain.consumeMData
        let args := view.getAppArgs
        unless view.getAppFn.isConstOf ``NeZero && args.size == 3 &&
            args[0]!.consumeMData.isConstOf ``Nat do
          Lean.throwError "P043 outgoing target Expr: expected original Nat NeZero binder"
        let .bvar nIndex := args[2]!.consumeMData |
          Lean.throwError "P043 outgoing target Expr: NeZero binder does not reference n"
        unless nIndex == 0 do
          Lean.throwError "P043 outgoing target Expr: NeZero binder references a different parameter"
      rest := body
    match rest.consumeMData with
    | .forallE .. => Lean.throwError "P043 outgoing target Expr: extra telescope binder"
    | _ => pure ()
    if info.name == parentName then
      unless rest.consumeMData.getAppFn.isConstOf sectionName &&
          rest.consumeMData.getAppArgs.size == 9 do
        Lean.throwError "P043 outgoing target Expr: parent result is not the original SourceSection"
  let coreNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "r", "s"]
  let twoNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "delta", "mu", "s"]
  let parentNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "s0", "s2", "hs0", "hs2"]
  checkTelescope coreInfo coreNames true
  checkTelescope signedInfo coreNames true
  checkTelescope oldTwoInfo twoNames false
  checkTelescope orderedTwoInfo twoNames false
  checkTelescope parentInfo parentNames false
  for (idx, name) in
      [(0, "x"), (1, "d"), (2, "n"), (4, "S"), (5, "hS"), (6, "hAb"),
       (7, "anchor"), (8, "hn"), (9, "w"), (10, "D26")] do
    let decl ← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple name)
    let .fvar actualId := oldTwoArgs[idx]!.consumeMData |
      Lean.throwError "P043 outgoing target Expr: original shared argument is not a local variable"
    unless actualId == decl.fvarId do
      Lean.throwError "P043 outgoing target Expr: shared argument differs from the original local"
  for (idx, name) in [(11, "delta"), (12, "mu"), (13, "s")] do
    let decl ← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple name)
    let .fvar actualId := oldTwoArgs[idx]!.consumeMData |
      Lean.throwError "P043 outgoing target Expr: two-core argument is not a local variable"
    unless actualId == decl.fvarId do
      Lean.throwError "P043 outgoing target Expr: two-core argument differs from the original local"
  let .fvar instanceId := oldTwoArgs[3]!.consumeMData |
    Lean.throwError "P043 outgoing target Expr: original NeZero argument is not a local instance"
  let lctx ← Lean.MonadLCtx.getLCtx
  let some instanceDecl := lctx.find? instanceId |
    Lean.throwError "P043 outgoing target Expr: original NeZero instance is missing"
  let instanceType ← Lean.instantiateMVars instanceDecl.type
  let instanceArgs := instanceType.consumeMData.getAppArgs
  unless instanceType.consumeMData.getAppFn.isConstOf ``NeZero && instanceArgs.size == 3 &&
      instanceArgs[0]!.consumeMData.isConstOf ``Nat do
    Lean.throwError "P043 outgoing target Expr: original instance is not Nat NeZero"
  let nDecl ← Lean.Meta.getLocalDeclFromUserName `n
  let .fvar instanceN := instanceArgs[2]!.consumeMData |
    Lean.throwError "P043 outgoing target Expr: instance does not use the original local n"
  unless instanceN == nDecl.fvarId do
    Lean.throwError "P043 outgoing target Expr: instance n differs"
  let coreArgs := #[oldTwoArgs[0]!, oldTwoArgs[1]!, oldTwoArgs[2]!, oldTwoArgs[3]!,
    oldTwoArgs[4]!, oldTwoArgs[5]!, oldTwoArgs[6]!, oldTwoArgs[7]!, oldTwoArgs[8]!, oldTwoArgs[9]!,
    oldTwoArgs[10]!, Lean.mkNatLit 0, scalarInputValue]
  let c0Value := Lean.mkAppN (Lean.mkConst coreName levels) coreArgs
  let orderedTwoValue := Lean.mkAppN (Lean.mkConst orderedTwoName levels) oldTwoArgs
  let coreTwoArgs := #[coreArgs[0]!, coreArgs[1]!, coreArgs[2]!, coreArgs[3]!,
    coreArgs[4]!, coreArgs[5]!, coreArgs[6]!, coreArgs[7]!, coreArgs[8]!, coreArgs[9]!,
    coreArgs[10]!, Lean.mkNatLit 2, orderedTwoValue]
  let signedZero := Lean.mkAppN (Lean.mkConst signedName levels) coreArgs
  let signedTwo := Lean.mkAppN (Lean.mkConst signedName levels) coreTwoArgs
  let posDecl ← Lean.Meta.getLocalDeclFromUserName `pos
  let hRDecl ← Lean.Meta.getLocalDeclFromUserName `hR
  unless posValue.consumeMData == Lean.mkFVar posDecl.fvarId &&
      hRValue.consumeMData == Lean.mkFVar hRDecl.fvarId do
    Lean.throwError "P043 outgoing inferred source: original pos or hR argument differs"
  let parentArgs := #[coreArgs[0]!, coreArgs[1]!, coreArgs[2]!, coreArgs[3]!,
    coreArgs[4]!, coreArgs[5]!, coreArgs[6]!, coreArgs[7]!, coreArgs[8]!, coreArgs[9]!,
    posValue, hRValue, coreArgs[10]!,
    c0Value, c2Value, signedZero, signedTwo]
  let produced := Lean.mkAppN (Lean.mkConst parentName levels) parentArgs
  if produced.hasMVar then
    Lean.throwError "P043 outgoing target Expr: unresolved produced metavariable"
  pure ()
  let producedType ← instantiateMVars (← inferType produced)
  if producedType.hasMVar then
    throwError "P043 outgoing inferred source: unresolved original result type"
  unless producedType.consumeMData.getAppFn.isConstOf sectionName &&
      producedType.consumeMData.getAppArgs.size == 9 do
    throwError "P043 outgoing inferred source: result is not the original full SourceSection"
  pure ()
  return produced

p043_cap_observe "sourceSectionInferredOriginalValue"
private def p043OriginalOutgoingSourceSectionValue (s : (Chan).TargetCore) :=
  p043_cap_original_source_value% (s.1) ,
    (oldTwo x d n S hS hAb anchor hn w D26 delta mu s) , pos , hR

p043_cap_observe "sourceSection"
def sourceSection := @p043OriginalOutgoingSourceSectionValue.{u}

run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalOutgoingSourceSectionValue
  let publicInfo ← Lean.getConstInfo ``sourceSection
  let publicValue ← match publicInfo with
    | .defnInfo value => pure value.value
    | _ => throwError "The original outgoing source section must remain a definition"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Outgoing source alias changed the whole original inferred type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Outgoing source alias is not the unapplied original value constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "delta", "mu", "pos", "hR", "s"]
  let mut rest := publicInfo.type
  for idx in List.range expectedNames.size do
    let .forallE name _ body info := rest.consumeMData |
      throwError "Outgoing source alias has too few original arguments"
    unless info == (if idx == 3 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default) do
      throwError "Outgoing source alias changed an original implicit binder"
    if idx != 3 then
      unless name == Lean.Name.mkSimple expectedNames[idx]! do
        throwError "Outgoing source alias changed original argument name or order"
    rest := body
  match rest.consumeMData with
  | .forallE .. => throwError "Outgoing source alias has extra arguments"
  | _ => pure ()
  pure ()

end P043OutgoingTargetSourceSectionBudget

p043_cap_observe "scalar_smooth" -- CP358_REMAINING_CAP_OBSERVATION_ONLY
theorem scalar_smooth (s : (Chan).TargetCore) (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ ((sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).scalar q)
      (outgoing809NormalizedChart x d n S hn q).domain :=
  P043RotationOutgoingTensorSource.scalar_smooth x d n S hS hAb anchor hn w
    (oldCore x d n S hS hAb anchor hn w D26 s.1) q

p043_cap_observe "two_smooth" -- CP358_REMAINING_CAP_OBSERVATION_ONLY
theorem two_smooth (s : (Chan).TargetCore) (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ ((sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).two q)
      (outgoing809NormalizedChart x d n S hn q).domain :=
  P043RotationOutgoingTargetSource.two_smooth x d n S hS hAb anchor hn w
    (oldTwo x d n S hS hAb anchor hn w D26 delta mu s) q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource
end

end P043N04CapTargetAssemblyPart5
