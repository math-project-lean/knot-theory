import P043RotationCompactCapsTargetGeometry
import P043TargetOrderedTwoLinearity
import P043GlobalTargetReadbacksAssembly
set_option linter.unusedSectionVars false


/- CP504 conditional type elaborator. Read the exact original source domains.
Return only a type expression; ordinary checks and all original proofs remain. -/
namespace P043GlobalOriginalTargetCoreDomain
open Lean Elab Term

private def sourceName : Name :=
  ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget.source
private def originalNames : Array Name :=
  #[`x, `d, `n, Name.anonymous, `S, `hS, `hAb, `anchor, `hn, `w,
    `pos, `hR, `D26, `di, `mi, `dout, `mout, `si, `so]
private def closed (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLevelMVar && !e.hasLooseBVars

private def record (label phase : String) (rows : List (String × Json) := [])
    : CoreM Unit := do
  pure ()

private def checkedSource : CoreM ConstantInfo := do
  let info ← getConstInfo sourceName
  let .defnInfo definition := info
    | throwError "Global input-domain supplier is not the original ordinary source definition"
  unless info.levelParams == [`u] && closed info.type && closed definition.value do
    throwError "Global input-domain source changed its closed type/value or original universe"
  let mut cursor := info.type
  for index in [:19] do
    let .forallE name domain body kind := cursor.consumeMData
      | throwError "Global input-domain source lost an original full19 binder"
    unless kind == (if index == 3 then .instImplicit else .default) &&
        (index == 3 || name == originalNames[index]!) do
      throwError "Global input-domain source changed full19 order or binder kinds"
    if index == 3 then
      unless domain.consumeMData.isAppOfArity ``NeZero 3 &&
          domain.consumeMData.getAppArgs[2]!.consumeMData == .bvar 0 do
        throwError "Global input-domain source changed its exact NeZero n position"
    cursor := body
  unless cursor.consumeMData.getAppFn ==
      Lean.mkConst ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSection
        [.param `u, .zero] && cursor.consumeMData.getAppArgs.size == 9 do
    throwError "Global input-domain source changed its original complete SourceSection result"
  return info

private def exactOriginalB (args types : Array Expr) : CoreM Expr := do
  let pairedName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.Paired
  let info ← getConstInfo pairedName
  let .defnInfo definition := info
    | throwError "Global original Paired supplier is not its ordinary checked definition"
  unless info.levelParams == [`u] && closed info.type && closed definition.value do
    throwError "Global original Paired supplier changed its closed type/value or universe"
  let names : Array Name := #[`x, `d, `n, `S, `hn, `anchor]
  let indices : Array Nat := #[0, 1, 2, 4, 8, 7]
  let pairedArgs := indices.map (fun index => args[index]!)
  unless types[9]! == mkAppN (mkConst pairedName [.param `u]) pairedArgs do
    throwError "Global w changed its exact original six-argument Paired carrier"
  let mut typ := info.type.instantiateLevelParams info.levelParams [.param `u]
  let mut value := definition.value.instantiateLevelParams info.levelParams [.param `u]
  for index in [:6] do
    let .forallE typeName typeDomain typeBody typeKind := typ.consumeMData
      | throwError "Global original Paired lost a full6 type binder"
    let .lam valueName valueDomain valueBody valueKind := value.consumeMData
      | throwError "Global original Paired lost a full6 value lambda"
    unless typeName == names[index]! && valueName == typeName &&
        typeKind == .default && valueKind == .default &&
        typeDomain == types[indices[index]!]! && valueDomain == typeDomain do
      throwError "Global original Paired changed a full6 name, carrier or lambda domain"
    typ := typeBody.instantiate1 pairedArgs[index]!
    value := valueBody.instantiate1 pairedArgs[index]!
  match typ.consumeMData with
  | .sort _ => pure ()
  | _ => throwError "Global original Paired acquired an extra type binder or trailing type let"
  unless value.consumeMData.getAppFn ==
      Lean.mkConst ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
        [.zero, .zero] && value.consumeMData.getAppArgs.size == 8 &&
      !value.hasMVar && !value.hasLevelMVar && !value.hasLooseBVars do
    throwError "Global original Paired value lost its exact eight-argument PairedShape carrier"
  -- These preserved stored shape arguments only authenticate the original B.
  -- The returned TargetCore remains the unmodified saved source domain.
  return mkAppN
    (mkConst ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
      [.zero, .zero]) (value.consumeMData.getAppArgs.push args[9]!)

private def checkedDomain (domain : Expr) (outgoing : Bool)
    (args : Array Expr) (originalB : Expr) : CoreM Unit := do
  let domain := domain.consumeMData
  unless domain.getAppFn ==
      Lean.mkConst ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity.OriginalNativeAnalyticChannel.TargetCore
        [.zero, .param `u] && domain.getAppArgs.size == 1 do
    throwError "Global input-domain changed its exact TargetCore carrier or universes"
  let channel := domain.getAppArgs[0]!.consumeMData
  let channelName := if outgoing then
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical.channel
    else ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalChannel.channel
  unless channel.getAppFn == Lean.mkConst channelName [.param `u] &&
      channel.getAppArgs.size == 13 do
    throwError "Global input-domain changed its original physical channel or full13 arity"
  -- Actual saved order is x,d,n,hn,S,NeZero,hS,hAb,anchor,B,D26,delta,mu.
  let expected := #[args[0]!, args[1]!, args[2]!, args[8]!, args[4]!, args[3]!,
    args[5]!, args[6]!, args[7]!, originalB, args[12]!,
    args[if outgoing then 15 else 13]!, args[if outgoing then 16 else 14]!]
  for index in [:13] do
    unless channel.getAppArgs[index]! == expected[index]! do
      throwError ("Global input-domain changed an exact original channel argument at " ++ toString index)

private def checkOriginalFreeVariables (domain : Expr) (args : Array Expr)
    : CoreM Nat := do
  unless !domain.hasMVar && !domain.hasLevelMVar && !domain.hasLooseBVars do
    throwError "Global extracted input domain contains unresolved or loose variables"
  let mut pending : Array Expr := #[domain]
  let mut seen : ExprStructMap Bool := {}
  let mut next := 0
  while next < pending.size && next < 200000 do
    let e := pending[next]!
    next := next + 1
    if seen.contains e then continue
    seen := seen.insert e true
    match e with
    | .fvar _ => unless args.contains e do
        throwError "Global extracted input domain has a non-original free variable"
    | .app fn arg => pending := pending.push fn |>.push arg
    | .lam _ domain body _ | .forallE _ domain body _ =>
      pending := pending.push domain |>.push body
    | .letE _ domain value body _ => pending := pending.push domain |>.push value |>.push body
    | .mdata _ body | .proj _ _ body => pending := pending.push body
    | _ => pure ()
  unless next == pending.size do
    throwError "Global extracted input-domain scan exceeded its disclosed 200000-node bound"
  return next

private def buildDomain (outgoing : Bool) : TermElabM Expr := do
  let label := if outgoing then "outgoing" else "incoming"
  record label "ENTRY"
  let info ← checkedSource
  let lctx ← getLCtx
  let snapshot ← MonadMCtx.getMCtx
  let resolveExisting := fun (e : Expr) => (instantiateMVarsCore snapshot e).1
  let mut cursor := info.type.instantiateLevelParams info.levelParams [.param `u]
  let mut args : Array Expr := #[]
  let mut types : Array Expr := #[]
  for index in [:17] do
    let .forallE _ domain body kind := cursor.consumeMData
      | throwError "Global source lost one of its seventeen original context binders"
    let domain := resolveExisting domain
    let mut matchingArgs : Array Expr := #[]
    let mut matchingTypes : Array Expr := #[]
    for decl in lctx do
      if index == 3 then
        if decl.binderInfo == .instImplicit && decl.type.consumeMData.isAppOfArity ``NeZero 3 then
          let actualType := resolveExisting decl.type
          if actualType == domain then
            matchingArgs := matchingArgs.push (resolveExisting decl.toExpr)
            matchingTypes := matchingTypes.push actualType
      else if decl.userName == originalNames[index]! && decl.binderInfo == .default then
        matchingArgs := matchingArgs.push (resolveExisting decl.toExpr)
        matchingTypes := matchingTypes.push (resolveExisting decl.type)
    unless matchingArgs.size == 1 && matchingTypes.size == 1 do
      throwError ("Global source requires one exact original context local at " ++ toString index)
    let arg := matchingArgs[0]!
    let actualType := matchingTypes[0]!
    unless kind == (if index == 3 then .instImplicit else .default) &&
        actualType == domain && arg.isFVar && !arg.hasMVar &&
        !arg.hasLevelMVar && !arg.hasLooseBVars &&
        !actualType.hasMVar && !actualType.hasLevelMVar && !actualType.hasLooseBVars do
      throwError ("Global source changed an exact original context carrier at " ++ toString index)
    args := args.push arg
    types := types.push actualType
    cursor := body.instantiate1 arg
  unless types[4]!.consumeMData.getAppFn ==
      Lean.mkConst ``KnotHolonomy.FullContracts20261013.ASDSetup.Raw [.param `u] do
    throwError "Global source changed the original S universe"
  unless types[3]!.consumeMData.isAppOfArity ``NeZero 3 &&
      types[3]!.consumeMData.getAppArgs[2]! == args[2]! do
    throwError "Global source changed the original NeZero n dictionary identity"
  let .forallE incomingName incoming afterIncoming incomingKind := cursor.consumeMData
    | throwError "Global source lost its incoming input at full19 index seventeen"
  let .forallE outgoingName outgoingDomain _ outgoingKind := afterIncoming.consumeMData
    | throwError "Global source lost its outgoing input at full19 index eighteen"
  unless incomingName == `si && outgoingName == `so &&
      incomingKind == .default && outgoingKind == .default do
    throwError "Global source changed the original si/so input order or kinds"
  let incoming := resolveExisting incoming
  let outgoingDomain := resolveExisting outgoingDomain
  -- so's saved domain is independent of si: never substitute a dummy input.
  unless !incoming.hasLooseBVars && !outgoingDomain.hasLooseBVars &&
      !incoming.hasMVar && !incoming.hasLevelMVar &&
      !outgoingDomain.hasMVar && !outgoingDomain.hasLevelMVar do
    throwError "Global extracted input domain unexpectedly depends on another input binder"
  let originalB ← exactOriginalB args types
  checkedDomain incoming false args originalB
  checkedDomain outgoingDomain true args originalB
  if outgoing then
    let mut incomingTypes : Array Expr := #[]
    for decl in lctx do
      if decl.userName == `si && decl.binderInfo == .default then
        incomingTypes := incomingTypes.push (resolveExisting decl.type)
    unless incomingTypes.size == 1 && incomingTypes[0]! == incoming do
      throwError "Global outgoing type lost the exact previously established original incoming carrier"
  let domain := if outgoing then outgoingDomain else incoming
  let selectedNodes ← checkOriginalFreeVariables domain args
  record label "RAW_DOMAIN_READY" [
    ("original_source_full_binders", toJson (19 : Nat)),
    ("original_context_arguments", toJson args.size),
    ("actual_NeZero_context_index", toJson (3 : Nat)),
    ("actual_NeZero_channel_index", toJson (5 : Nat)),
    ("both_original_channel_argument_counts", toJson (13 : Nat)),
    ("selected_domain_scan_steps", toJson selectedNodes),
    ("original_Paired_full6_value_and_exact_B_full9_checked", toJson true),
    ("all_context_carriers_raw_equal", toJson true),
    ("outgoing_domain_independent_of_si", toJson true)]
  return domain

syntax (name := p043GlobalOriginalIncomingCoreType) "p043_global_original_incoming_core_type%" : term
syntax (name := p043GlobalOriginalOutgoingCoreType) "p043_global_original_outgoing_core_type%" : term

@[term_elab p043GlobalOriginalIncomingCoreType]
def elabOriginalIncomingCoreType : TermElab := fun _ expectedType? => do
  let domain ← buildDomain false
  let checked ← ensureHasType expectedType? domain
  unless checked == domain do
    throwError "Ordinary incoming type elaboration changed the exact original saved domain"
  record "incoming" "ORDINARY_TYPE_RETURNED"
  return checked

@[term_elab p043GlobalOriginalOutgoingCoreType]
def elabOriginalOutgoingCoreType : TermElab := fun _ expectedType? => do
  let domain ← buildDomain true
  let checked ← ensureHasType expectedType? domain
  unless checked == domain do
    throwError "Ordinary outgoing type elaboration changed the exact original saved domain"
  record "outgoing" "ORDINARY_TYPE_RETURNED"
  return checked

end P043GlobalOriginalTargetCoreDomain



/-! Preserved helper: P043RotationCompactCapsTargetReadbacks. -/
section P043GlobalTargetReadbacksAssemblyPart2

/-! Actual scalar and ordered-two readings of the genuine cap target column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart)
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open ASDNormalConventions ASDCharacteristicNumbers
open P037OriginalSourceSections P037PairedNative P037OriginalFlat P043RotationNativeLocalField
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor) (di mi dout mout : ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dout mout
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor
local notation "post" => (frame).symm.toContinuousLinearEquiv.toContinuousLinearMap
variable (si : p043_global_original_incoming_core_type%)
  (so : p043_global_original_outgoing_core_type%)
local notation "src" => source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so
local notation "fullSrc" => full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so
local notation "full0" => P043RotationFullOrderedSection.scalar fullSrc
  (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
local notation "full2" => P043RotationFullOrderedSection.two fullSrc
  (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
local notation "twoI" => P043RotationIncomingTargetSource.orderedTwo n x d S hS hAb anchor hn w D26 di mi si

p043_channel_observe "global_target_003_full_scalar_incoming" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_scalar_incoming (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn a).domain) :
    (full0).value (.inr (.inl a)) z=
      g ((incoming949Chart x d n S hn a).projection z) •
        (post).compContinuousMultilinearMap (si.1.val () z) := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hScalarRead := P043RotationFullOrderedSection.scalar_read fullSrc
    (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (.inr (.inl a)) z v
  refine hScalarRead.trans ?_
  change P043RotationCanonicalSection.multipliedScalar w.Q.D7.charts g src (.inr (.inl a)) z=_
  have hSourceRead := P043RotationCanonicalSection.multipliedScalar_on_source
    w.Q.D7.charts src g w.Q.g w.Q.D5 (.inr a) z hz
  refine hSourceRead.trans ?_
  have hv : v=(Fin.elim0 : Fin 0→E4) := Subsingleton.elim _ _
  rw [hv]
  rfl

p043_channel_observe "global_target_004_full_two_incoming" -- P043_CP496_COMMAND_OBSERVATION_ONLY
set_option maxHeartbeats 1040000 in
theorem full_two_incoming (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming949Chart x d n S hn a).domain) :
    (full2).value (.inr (.inl a)) z=
      g ((incoming949Chart x d n S hn a).projection z) •
        (post).compContinuousMultilinearMap ((twoI).val () z) := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hTwoRead := P043RotationFullOrderedSection.two_read fullSrc
    (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (.inr (.inl a)) z v
  refine hTwoRead.trans ?_
  change (P043RotationCanonicalSection.multipliedTwo w.Q.D7.charts g src (.inr (.inl a)) z) v=_
  have hSourceRead := P043RotationCanonicalSection.multipliedTwo_on_source
    w.Q.D7.charts src g w.Q.g w.Q.D5 (.inr a) z hz
  have hSourcePointwise := congrArg
    (fun t : E4 [⋀^Fin 2]→L[ℝ]AdjointModel => t v) hSourceRead
  refine hSourcePointwise.trans ?_
  change g ((incoming949Chart x d n S hn a).projection z) •
    P043RotationIncomingTargetSource.two n x d S hS hAb anchor hn w D26 di mi si a z v=_
  have hAllSlots := P043RotationIncomingTargetSource.two_all_slots
    n x d S hS hAb anchor hn w D26 di mi si a z v
  have hScaledSlots := congrArg
    (fun u : AdjointModel =>
      g ((incoming949Chart x d n S hn a).projection z) • u) hAllSlots
  refine hScaledSlots.trans ?_
  rfl

local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "old" s => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26 s
local notation "twoO" => P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 dout mout so

p043_channel_observe "global_target_005_full_scalar_outgoing" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_scalar_outgoing (a : actual962FullPiece x d n) (z : E4)
    (hz : z∈(_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).domain) : letI := CS;
    (full0).value (.inl a) z=
      g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z) •
        (post).compContinuousMultilinearMap
          (localField x d S hS hAb anchor (𝓡 4) C cv (old so.1) (param a) z) := by
  letI := CS
  apply ContinuousMultilinearMap.ext
  intro v
  have hScalarRead := P043RotationFullOrderedSection.scalar_read fullSrc
    (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (.inl a) z v
  refine hScalarRead.trans ?_
  change P043RotationCanonicalSection.multipliedScalar w.Q.D7.charts g src (.inl a) z=_
  have hSourceRead := P043RotationCanonicalSection.multipliedScalar_on_source
    w.Q.D7.charts src g w.Q.g w.Q.D5 (.inl a) z hz
  refine hSourceRead.trans ?_
  change g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z) •
    P043RotationOutgoingTensorSource.ordered x d n S hS hAb anchor hn w (old so.1) a z Fin.elim0=_
  have hOrderedRead := P043RotationOutgoingTensorSource.ordered_apply
    x d n S hS hAb anchor hn w (old so.1) a z (Fin.elim0 : Fin 0→E4)
  have hScaledOrderedRead := congrArg
    (fun u : AdjointModel =>
      g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z) • u) hOrderedRead
  refine hScaledOrderedRead.trans ?_
  have hv : v=(Fin.elim0 : Fin 0→E4) := Subsingleton.elim _ _
  rw [hv]
  rfl

p043_channel_observe "global_target_006_full_two_outgoing" -- P043_CP496_COMMAND_OBSERVATION_ONLY
set_option maxHeartbeats 1040000 in
theorem full_two_outgoing (a : actual962FullPiece x d n) (z : E4)
    (hz : z∈(_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).domain) : letI := CS;
    (full2).value (.inl a) z=
      g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z) •
        (post).compContinuousMultilinearMap
          (localField x d S hS hAb anchor (𝓡 4) C cv (old twoO) (param a) z) := by
  letI := CS
  apply ContinuousMultilinearMap.ext
  intro v
  have hTwoRead := P043RotationFullOrderedSection.two_read fullSrc
    (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (.inl a) z v
  refine hTwoRead.trans ?_
  change (P043RotationCanonicalSection.multipliedTwo w.Q.D7.charts g src (.inl a) z) v=_
  have hSourceRead := P043RotationCanonicalSection.multipliedTwo_on_source
    w.Q.D7.charts src g w.Q.g w.Q.D5 (.inl a) z hz
  have hSourceReadPointwise := congrArg
    (fun t : E4 [⋀^Fin 2]→L[ℝ]AdjointModel => t v) hSourceRead
  refine hSourceReadPointwise.trans ?_
  change g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z) •
    (P043RotationOutgoingPhysicalTargetSource.sourceSection x d n S hS hAb anchor hn w D26
      dout mout pos hR so).two a z v=_
  have hAllSlots := P043RotationOutgoingPhysicalTargetSource.two_all_slots
    x d n S hS hAb anchor hn w D26 dout mout pos hR so a z v
  have hScaledAllSlots := congrArg
    (fun u : AdjointModel =>
      g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z) • u) hAllSlots
  refine hScaledAllSlots.trans ?_
  have hOrderedRead := P043RotationOutgoingTensorSource.ordered_apply
    x d n S hS hAb anchor hn w (old twoO) a z v
  have hScaledOrderedRead := congrArg
    (fun u : AdjointModel =>
      g ((_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn a).projection z) • u) hOrderedRead
  refine hScaledOrderedRead.trans ?_
  rfl

p043_channel_observe "global_target_007_full_scalar_zero" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_scalar_zero (i : Normalized809Index x d n S) (z : E4)
    (hg : g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0) :
    (full0).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hScalarRead := P043RotationFullOrderedSection.scalar_read fullSrc
    (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    i z v
  refine hScalarRead.trans ?_
  change P043RotationCanonicalSection.multipliedScalar w.Q.D7.charts g src i z=0
  change g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) •
    P037OriginalSourceSections.canonicalScalar src i z = 0
  exact (congrArg
    (fun c : ℝ => c • P037OriginalSourceSections.canonicalScalar src i z) hg).trans
    (zero_smul ℝ (P037OriginalSourceSections.canonicalScalar src i z))

p043_channel_observe "global_target_008_full_two_zero" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_two_zero (i : Normalized809Index x d n S) (z : E4)
    (hg : g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0) :
    (full2).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hTwoRead := P043RotationFullOrderedSection.two_read fullSrc
    (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    i z v
  refine hTwoRead.trans ?_
  change (P043RotationCanonicalSection.multipliedTwo w.Q.D7.charts g src i z) v=0
  have hMapZero := (congrArg
    (fun c : ℝ => c • P037OriginalSourceSections.canonicalTwo src i z) hg).trans
    (zero_smul ℝ (P037OriginalSourceSections.canonicalTwo src i z))
  have hPointwiseZero := congrArg
    (fun t : E4 [⋀^Fin 2]→L[ℝ]AdjointModel => t v) hMapZero
  refine hPointwiseZero.trans ?_
  rfl

#print axioms full_scalar_incoming
#print axioms full_two_incoming
#print axioms full_scalar_outgoing
#print axioms full_two_outgoing
#print axioms full_two_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget

end
end P043GlobalTargetReadbacksAssemblyPart2

