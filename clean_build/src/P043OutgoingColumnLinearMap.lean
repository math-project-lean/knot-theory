import P043OutgoingLinearConstruction

section P043SourceLocalInverseAssemblyPart3
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactToOutgoingLinear; exact post-import bytes follow. -/
section SourceAssemblyPart5

/-! The actual gC→outgoing-cap inverse column on the unchanged same-Q
selected compact core and the original outgoing physical quotient channel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance outgoingReadbackTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29


attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

/- The generator returns the unchanged guarded generic proof expression.
The next private definition and the full original literal theorem are ordinary
kernel-checked declarations. No declaration is injected into the environment. -/
set_option backward.do.legacy true in
elab "p043_outgoing_original_function_whole_proof%" : term => do
  let observeStage (stage : String) : Lean.Elab.Term.TermElabM Unit := do
    pure ()
  observeStage "BODY_ENTERED"
  let xSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "x")⟩
  let dSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "d")⟩
  let nSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "n")⟩
  let SSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "S")⟩
  let hSSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "hS")⟩
  let hAbSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "hAb")⟩
  let anchorSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "anchor")⟩
  let hnSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "hn")⟩
  let wSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "w")⟩
  let posSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "pos")⟩
  let hRSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "hR")⟩
  let D26Syntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "D26")⟩
  let sSyntax : Lean.TSyntax `term := ⟨Lean.mkIdent (Lean.Name.mkSimple "s")⟩
  let originalLiteral ← Lean.Elab.Term.elabTerm
    (← `(term| linear $xSyntax $dSyntax $nSyntax $SSyntax $hSSyntax $hAbSyntax $anchorSyntax $hnSyntax $wSyntax $posSyntax $hRSyntax $D26Syntax $sSyntax =
      core $xSyntax $dSyntax $nSyntax $SSyntax $hSSyntax $hAbSyntax $anchorSyntax $hnSyntax $wSyntax $posSyntax $hRSyntax $D26Syntax $sSyntax)) (some (Lean.mkSort .zero))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let readbackType ← Lean.instantiateMVars originalLiteral
  if readbackType.hasMVar || readbackType.hasLevelMVar || readbackType.hasLooseBVars then
    throwError "Original function readback goal contains unresolved or loose variables"
  let .const equalityName equalityLevels := readbackType.getAppFn.consumeMData
    | throwError "Original function readback is not an equality application"
  let equalityArgs := readbackType.getAppArgs
  unless equalityName == ``Eq && equalityLevels.length == 1 && equalityArgs.size == 3 do
    throwError "Original function readback changed the exact equality arity or universe"
  let leftSide := equalityArgs[1]!.consumeMData
  let rightSide := equalityArgs[2]!.consumeMData
  unless leftSide.getAppFn.isConstOf ``DFunLike.coe && leftSide.getAppArgs.size == 6 do
    throwError "Original function readback lost the exact public bundled-map evaluation"
  let coeArgs := leftSide.getAppArgs
  let originalMap := coeArgs[4]!.consumeMData
  unless originalMap.getAppFn.isConstOf ``linear && originalMap.getAppArgs.size == 13 do
    throwError "Original function readback changed the original public linear map"
  let .fvar originalSourceId := coeArgs[5]!.consumeMData
    | throwError "Original outgoing function input is not the original local variable"
  let sourceDecl ← originalSourceId.getDecl
  let sourceType ← Lean.instantiateMVars sourceDecl.type
  unless sourceDecl.userName == Lean.Name.mkSimple "s" &&
      sourceDecl.binderInfo == Lean.BinderInfo.default do
    throwError "Original outgoing function changed the original input binder"
  if sourceType.hasMVar || sourceType.hasLevelMVar || sourceType.hasLooseBVars then
    throwError "Original outgoing function input type has unresolved or loose variables"
  let literalMapType := coeArgs[0]!.consumeMData
  unless literalMapType.getAppFn.isConstOf ``LinearMap && literalMapType.getAppArgs.size == 11 do
    throwError "Original function readback changed the actual bundled-map carrier"
  let mapTypeArgs := literalMapType.getAppArgs
  unless mapTypeArgs[0]!.consumeMData.isConstOf ``Real &&
      mapTypeArgs[1]!.consumeMData.isConstOf ``Real &&
      mapTypeArgs[4]!.consumeMData.getAppFn.isConstOf ``RingHom.id &&
      mapTypeArgs[5]!.consumeMData == sourceType.consumeMData &&
      coeArgs[1]!.consumeMData == sourceType.consumeMData &&
      mapTypeArgs[6]!.consumeMData == equalityArgs[0]!.consumeMData do
    throwError "Original function readback changed a scalar, domain or equality-result carrier"
  unless rightSide.getAppFn.isConstOf ``core && rightSide.getAppArgs.size == 14 do
    throwError "Original function readback lost the exact original core application"
  let coreArgs := rightSide.getAppArgs
  let contextArgs := originalMap.getAppArgs
  for index in [:13] do
    unless coreArgs[index]!.consumeMData == contextArgs[index]!.consumeMData do
      throwError "Original function readback changed an original context or weight argument"
  unless coreArgs[13]!.consumeMData == coeArgs[5]!.consumeMData do
    throwError "Original outgoing function changed the exact original input"
  let .const publicMapName publicMapLevels := originalMap.getAppFn.consumeMData
    | throwError "Original function readback lost the public constant universe application"
  let .defnInfo originalMapInfo ← Lean.getConstInfo publicMapName
    | throwError "Original outgoing public map is not its existing definition"
  unless originalMapInfo.name == ``linear &&
      publicMapLevels.length == originalMapInfo.levelParams.length do
    throwError "Original outgoing map changed its exact declaration or universe arity"
  let originalMapBody := originalMapInfo.value.instantiateLevelParams
    originalMapInfo.levelParams publicMapLevels
  let originalConstructor :=
    (Lean.mkAppN originalMapBody contextArgs).headBeta.consumeMData
  let .const mapConstructorName mapConstructorLevels := originalConstructor.getAppFn.consumeMData
    | throwError "Original outgoing bundle body does not expose its actual constructor"
  let mapConstructorArgs := originalConstructor.getAppArgs
  unless mapConstructorName == ``LinearMap.mk && mapConstructorLevels.length == 4 &&
      mapConstructorArgs.size == 13 do
    throwError "Original outgoing bundle changed its exact LinearMap constructor shape"
  let .const literalMapName literalMapLevels := literalMapType.getAppFn.consumeMData
    | throwError "Original function readback map type has no exact universe application"
  unless literalMapName == ``LinearMap && literalMapLevels == mapConstructorLevels do
    throwError "Original outgoing constructor changed the actual map type universes"
  -- Bounded read-only localization before the unchanged exact argument guard.
  let describeExpr (term : Lean.Expr) : Lean.Json := Id.run do
    let value := term.consumeMData
    let tag := match value with
      | .bvar _ => "bvar" | .fvar _ => "fvar" | .mvar _ => "mvar"
      | .sort _ => "sort" | .const _ _ => "const" | .app _ _ => "app"
      | .lam _ _ _ _ => "lam" | .forallE _ _ _ _ => "forall"
      | .letE _ _ _ _ _ => "let" | .lit _ => "literal"
      | .mdata _ _ => "metadata" | .proj _ _ _ => "projection"
    let head := match value.getAppFn.consumeMData with
      | .const name levels => Lean.Json.mkObj [
          ("name", Lean.toJson name.toString), ("levels", Lean.toJson (reprStr levels))]
      | .fvar id => Lean.Json.mkObj [("fvar", Lean.toJson id.name.toString)]
      | .bvar index => Lean.Json.mkObj [("bvar", Lean.toJson index)]
      | .proj name index _ => Lean.Json.mkObj [
          ("projection", Lean.toJson name.toString), ("index", Lean.toJson index)]
      | _ => Lean.Json.mkObj [("non_constant_head", Lean.toJson true)]
    return Lean.Json.mkObj [
      ("tag", Lean.toJson tag), ("head", head),
      ("application_arity", Lean.toJson value.getAppArgs.size),
      ("hash_not_identity_proof", Lean.toJson (toString value.hash))]
  let firstDifferent (fuel : Nat) (initialPath : String)
      (initialLeft initialRight : Lean.Expr) : Option Lean.Json := Id.run do
    let mut left := initialLeft.consumeMData
    let mut right := initialRight.consumeMData
    let mut path := initialPath
    for depth in [:fuel + 1] do
      left := left.consumeMData
      right := right.consumeMData
      if left == right then return none
      let leaf := Lean.Json.mkObj [
        ("path", Lean.toJson path), ("remaining_depth", Lean.toJson (fuel - depth)),
        ("constructor_argument", describeExpr left),
        ("literal_argument", describeExpr right)]
      if depth == fuel then return some leaf
      let next : Option (Lean.Expr × Lean.Expr × String) := match left, right with
        | .app lf la, .app rf ra =>
          if lf.consumeMData != rf.consumeMData then some (lf, rf, "/fn")
          else some (la, ra, "/arg")
        | .lam _ lt lb lbi, .lam _ rt rb rbi
        | .forallE _ lt lb lbi, .forallE _ rt rb rbi =>
          if lbi != rbi then none
          else if lt.consumeMData != rt.consumeMData then some (lt, rt, "/binder_type")
          else some (lb, rb, "/binder_body")
        | .letE _ lt lv lb ln, .letE _ rt rv rb rn =>
          if ln != rn then none
          else if lt.consumeMData != rt.consumeMData then some (lt, rt, "/let_type")
          else if lv.consumeMData != rv.consumeMData then some (lv, rv, "/let_value")
          else some (lb, rb, "/let_body")
        | .proj ln li lv, .proj rn ri rv =>
          if ln != rn || li != ri then none
          else some (lv, rv, "/projection_value")
        | _, _ => none
      match next with
      | none => return some leaf
      | some (nextLeft, nextRight, suffix) =>
        left := nextLeft
        right := nextRight
        path := path ++ suffix
    return none
  pure ()
  -- Only the six proof aliases observed in the original Module declarations may
  -- be unfolded in a comparison view. The actual constructor fields are untouched.
  let observedProofs : Array (String × Lean.Name × Lean.Name) := #[
    ("source_proof_1", Lean.Name.str ``p043OutgoingOriginalSourceModule "_proof_1", ``smulCommClass_self),
    ("target_proof_1", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_1", ``P037OutgoingAtlas.charts_cover),
    ("target_proof_2", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_2",
      ``KnotHolonomy.FullContracts20261013.ASDAdjoint.fiberFiniteDimensional),
    ("target_proof_3", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_3",
      ``KnotHolonomy.FullContracts20261013.ASDAdjoint.fiberCompleteSpace),
    ("target_proof_4", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_4", ``IsScalarTower.left),
    ("target_proof_5", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_5", ``smulCommClass_self)]
  let mut observedProofLevels : Array (Lean.Name × Array (List Lean.Level)) := #[]
  -- Capture every stored type, body, and actual occurrence before layout assertions.
  for (label, proofName, _) in observedProofs do
    let proofInfo ← Lean.getConstInfo proofName
    let (proofValue?, declarationKind) := match proofInfo with
      | .thmInfo info => (some info.value, "theorem")
      | .defnInfo info => (some info.value, "definition")
      | .opaqueInfo info => (some info.value, "opaque")
      | .axiomInfo _ => (none, "axiom")
      | _ => (none, "other")
    let mut expressions : Array (String × Lean.Expr) := #[ ("stored_type", proofInfo.type) ]
    if let some value := proofValue? then
      expressions := expressions.push ("stored_body", value)
    let mut todo : Array (Lean.Expr × Nat × Nat) := #[]
    for index in [5:9] do
      todo := todo.push (mapConstructorArgs[index]!, 0, index)
    let mut seen : Array (Lean.ExprStructMap Bool) := Array.replicate 128 {}
    let mut occurrences : Array Lean.Json := #[]
    let mut actualLevelLists : Array (List Lean.Level) := #[]
    let mut visits : Nat := 0
    for _ in [:250000] do
      if todo.isEmpty then break
      let (value, depth, index) := todo.back!
      todo := todo.pop
      unless depth < seen.size do
        throwError "Observed outgoing proof occurrence diagnostic exceeded binder depth128"
      let key := Lean.ExprStructEq.mk value
      let seenAtDepth : Lean.ExprStructMap Bool := seen[depth]!
      if (seenAtDepth[key]?).isSome then continue
      seen := seen.set! depth (seenAtDepth.insert key true)
      visits := visits + 1
      let term := value.consumeMData
      if term.getAppFn.consumeMData.isConstOf proofName then
        let .const _ levels := term.getAppFn.consumeMData
          | throwError "Observed outgoing proof occurrence lost its actual constant levels"
        if !actualLevelLists.contains levels then
          actualLevelLists := actualLevelLists.push levels
        let occurrenceLabel := "occurrence_" ++ toString occurrences.size
        let args := term.getAppArgs
        expressions := expressions.push (occurrenceLabel, term)
        let mut argumentRows : Array Lean.Json := #[]
        for argIndex in [:args.size] do
          let argumentLabel := occurrenceLabel ++ "_argument_" ++ toString argIndex
          expressions := expressions.push (argumentLabel, args[argIndex]!)
          argumentRows := argumentRows.push (Lean.Json.mkObj [
            ("argument_index", Lean.toJson argIndex),
            ("expression_label", Lean.toJson argumentLabel),
            ("summary", describeExpr args[argIndex]!)])
          todo := todo.push (args[argIndex]!, depth, index)
        occurrences := occurrences.push (Lean.Json.mkObj [
          ("expression_label", Lean.toJson occurrenceLabel),
          ("representative_constructor_argument", Lean.toJson index),
          ("binder_depth", Lean.toJson depth),
          ("actual_levels", Lean.toJson (reprStr levels)),
          ("actual_level_count", Lean.toJson levels.length),
          ("actual_arguments", Lean.Json.arr argumentRows)])
      else
        match term with
        | .app f a => todo := todo.push (f, depth, index) |>.push (a, depth, index)
        | .lam _ type body _ | .forallE _ type body _ =>
          todo := todo.push (type, depth, index) |>.push (body, depth + 1, index)
        | .letE _ type value body _ =>
          todo := todo.push (type, depth, index) |>.push (value, depth, index) |>.push (body, depth + 1, index)
        | .proj _ _ body | .mdata _ body => todo := todo.push (body, depth, index)
        | _ => pure ()
    unless todo.isEmpty do
      throwError "Observed outgoing proof occurrence diagnostic exceeded250000 unique visits"
    observedProofLevels := observedProofLevels.push (proofName, actualLevelLists)
    pure ()
  let mut checkedProofAliases : Array (Lean.Name × List Lean.Name × Lean.Expr × Array (List Lean.Level)) := #[]
  let mut proofAliasRows : Array Lean.Json := #[]
  for (label, proofName, expectedSupplier) in observedProofs do
    let proofInfo ← Lean.getConstInfo proofName
    let (proofValue, declarationKind) ← match proofInfo with
      | .thmInfo info => pure (info.value, "theorem")
      | .defnInfo info => pure (info.value, "definition")
      | _ => throwError "Observed outgoing proof alias is not a stored proved declaration"
    let some (_, actualLevelLists) := observedProofLevels.find? (fun entry => entry.1 == proofName)
      | throwError "Observed outgoing proof alias has no recorded actual applications"
    unless !actualLevelLists.isEmpty &&
        actualLevelLists.all (fun levels => levels.length == proofInfo.levelParams.length) &&
        !proofInfo.type.hasMVar && !proofInfo.type.hasLevelMVar &&
        !proofInfo.type.hasFVar && !proofInfo.type.hasLooseBVars &&
        !proofValue.hasMVar && !proofValue.hasLevelMVar &&
        !proofValue.hasFVar && !proofValue.hasLooseBVars do
      throwError "Observed outgoing proof alias changed its own universe/type/body layout"
    unless ← Lean.Meta.isProp proofInfo.type do
      throwError "Observed outgoing alias is not proof-valued"
    let mut supplierBody := proofValue.consumeMData
    let mut proofBinders : Array Lean.Json := #[]
    for _ in [:64] do
      match supplierBody.consumeMData with
      | .lam name type body binderInfo =>
        proofBinders := proofBinders.push (Lean.Json.mkObj [
          ("name", Lean.toJson name.toString),
          ("binder_info", Lean.toJson (reprStr binderInfo)),
          ("type", describeExpr type)])
        supplierBody := body
      | .letE _ _ value body _ => supplierBody := body.instantiate1 value
      | _ => break
    unless supplierBody.getAppFn.consumeMData.isConstOf expectedSupplier do
      throwError "Observed outgoing proof alias has a different actual original supplier body"
    for usedName in proofValue.getUsedConstants do
      unless !observedProofs.any (fun entry => entry.2.1 == usedName) do
        throwError "Observed outgoing proof alias depends on another expanded alias"
    pure ()
    checkedProofAliases := checkedProofAliases.push (proofName, proofInfo.levelParams, proofValue, actualLevelLists)
    proofAliasRows := proofAliasRows.push (Lean.Json.mkObj [
      ("name", Lean.toJson proofName.toString),
      ("actual_original_supplier", Lean.toJson expectedSupplier.toString),
      ("proof_valued_checked", Lean.toJson true),
      ("body_lambda_count", Lean.toJson proofBinders.size)])
  unless checkedProofAliases.size == 6 do
    throwError "Observed outgoing proof alias validation count changed"
  let expandNamedOriginalProofs (value : Lean.Expr) : Lean.Expr :=
    Lean.Expr.replace (fun term =>
      match term.getAppFn.consumeMData with
      | .const name levels =>
        match checkedProofAliases.find? (fun entry => entry.1 == name) with
        | some (_, parameters, body, observedLevels) =>
          if parameters.length == levels.length && observedLevels.contains levels then
            some ((Lean.mkAppN (body.instantiateLevelParams parameters levels)
              term.getAppArgs).headBeta)
          else none
        | none => none
      | _ => none) value
  let mut normalizedArguments : Array Lean.Expr := #[]
  let mut normalizedArgumentRows : Array Lean.Json := #[]
  for index in [:11] do
    let actual := mapConstructorArgs[index]!
    let literal := mapTypeArgs[index]!
    let rawEqual := actual.consumeMData == literal.consumeMData
    let observedDifference := (#[5, 6, 7, 8] : Array Nat).contains index
    let comparisonView := if observedDifference then expandNamedOriginalProofs actual else actual
    normalizedArguments := normalizedArguments.push comparisonView
    normalizedArgumentRows := normalizedArgumentRows.push (Lean.Json.mkObj [
      ("argument_index", Lean.toJson index), ("raw_equal", Lean.toJson rawEqual),
      ("named_proof_comparison_equal", Lean.toJson (comparisonView.consumeMData == literal.consumeMData)),
      ("first_remaining_difference", (firstDifferent 96 "root" comparisonView literal).getD Lean.Json.null),
      ("actual_constructor_argument_replaced", Lean.toJson false)])
  pure ()
  for index in [:11] do
    unless normalizedArguments[index]!.consumeMData == mapTypeArgs[index]!.consumeMData do
      throwError "Original outgoing constructor argument remains different after the exact named proof-only comparison at index {index}"
  let originalAddConstructor := mapConstructorArgs[11]!.headBeta.consumeMData
  let .const addConstructorName addConstructorLevels := originalAddConstructor.getAppFn.consumeMData
    | throwError "Original additive field does not expose its actual constructor"
  let addConstructorArgs := originalAddConstructor.getAppArgs
  unless addConstructorName == ``AddHom.mk && addConstructorLevels.length == 2 &&
      addConstructorArgs.size == 6 &&
      (expandNamedOriginalProofs addConstructorArgs[0]!).consumeMData == mapTypeArgs[5]!.consumeMData &&
      (expandNamedOriginalProofs addConstructorArgs[1]!).consumeMData == mapTypeArgs[6]!.consumeMData do
    throwError "Original additive constructor changed its exact carriers or fields"
  let actualFunctionAtInput :=
    (Lean.mkApp addConstructorArgs[4]! coeArgs[5]!).headBeta.consumeMData
  unless actualFunctionAtInput.getAppFn.isConstOf ``core &&
      actualFunctionAtInput.getAppArgs.size == 14 do
    throwError "Original constructor function is not the exact original core application"
  let actualFunctionArgs := actualFunctionAtInput.getAppArgs
  for index in [:13] do
    unless actualFunctionArgs[index]!.consumeMData == contextArgs[index]!.consumeMData do
      throwError "Original constructor function changed an actual context or weight argument"
  unless actualFunctionArgs[13]!.consumeMData == coeArgs[5]!.consumeMData do
    throwError "Original outgoing constructor function changed the exact original input"
  observeStage "DEFINED_CONSTRUCTOR_EXTRACTED"
  let .thmInfo linearReadbackInfo ← Lean.getConstInfo ``LinearMap.coe_mk
    | throwError "Original generic LinearMap constructor readback is unavailable"
  let .thmInfo additiveReadbackInfo ← Lean.getConstInfo ``AddHom.coe_mk
    | throwError "Original generic AddHom constructor readback is unavailable"
  unless linearReadbackInfo.levelParams.length == 4 &&
      additiveReadbackInfo.levelParams.length == 2 do
    throwError "Original generic constructor readback universe layout changed"
  -- The pinned coe_mk binder order is R,S,M,N,semiringR,semiringS,
  -- addM,addN,moduleM,moduleN,sigma,f,h. Preserve every actual field.
  let linearReadback := Lean.mkAppN
    (Lean.mkConst linearReadbackInfo.name mapConstructorLevels)
    #[mapConstructorArgs[0]!, mapConstructorArgs[1]!,
      mapConstructorArgs[5]!, mapConstructorArgs[6]!,
      mapConstructorArgs[2]!, mapConstructorArgs[3]!,
      mapConstructorArgs[7]!, mapConstructorArgs[8]!,
      mapConstructorArgs[9]!, mapConstructorArgs[10]!,
      mapConstructorArgs[4]!, mapConstructorArgs[11]!, mapConstructorArgs[12]!]
  let additiveReadback := Lean.mkAppN
    (Lean.mkConst additiveReadbackInfo.name addConstructorLevels) addConstructorArgs
  observeStage "GENERIC_SUPPLIERS_READY"
  let linearEquality ← Lean.instantiateMVars (← Lean.Meta.inferType linearReadback)
  let additiveEquality ← Lean.instantiateMVars (← Lean.Meta.inferType additiveReadback)
  if linearEquality.hasMVar || linearEquality.hasLevelMVar || linearEquality.hasLooseBVars ||
      additiveEquality.hasMVar || additiveEquality.hasLevelMVar || additiveEquality.hasLooseBVars then
    throwError "Generic constructor readback retained unresolved or loose variables"
  let .const linearEqualityName functionEqualityLevels := linearEquality.getAppFn.consumeMData
    | throwError "Generic LinearMap readback did not return an equality"
  let .const additiveEqualityName additiveEqualityLevels := additiveEquality.getAppFn.consumeMData
    | throwError "Generic AddHom readback did not return an equality"
  let linearEqualityArgs := linearEquality.getAppArgs
  let additiveEqualityArgs := additiveEquality.getAppArgs
  unless linearEqualityName == ``Eq && additiveEqualityName == ``Eq &&
      functionEqualityLevels.length == 1 &&
      functionEqualityLevels == additiveEqualityLevels &&
      linearEqualityArgs.size == 3 && additiveEqualityArgs.size == 3 do
    throwError "Generic constructor readback equality or universe shape changed"
  unless linearEqualityArgs[0]!.consumeMData == additiveEqualityArgs[0]!.consumeMData &&
      linearEqualityArgs[2]!.consumeMData == additiveEqualityArgs[1]!.consumeMData do
    throwError "Generic constructor readbacks do not retain the identical function carrier and middle endpoint"
  let functionCarrier := linearEqualityArgs[0]!
  let .forallE _ functionDomain functionCodomain _ := functionCarrier.consumeMData
    | throwError "Generic constructor readback carrier is not the original function type"
  unless (expandNamedOriginalProofs functionDomain).consumeMData == sourceType.consumeMData &&
      !functionCodomain.hasLooseBVars &&
      (expandNamedOriginalProofs functionCodomain).consumeMData == equalityArgs[0]!.consumeMData do
    throwError "Generic constructor function readback changed the original domain or target"
  observeStage "GENERIC_TYPES_READ"
  -- Exact pinned Eq.trans order: alpha,a,b,c,h1,h2.
  let wholeFunctionReadback := Lean.mkAppN (Lean.mkConst ``Eq.trans functionEqualityLevels)
    #[functionCarrier, linearEqualityArgs[1]!, linearEqualityArgs[2]!,
      additiveEqualityArgs[2]!, linearReadback, additiveReadback]
  let evaluateOriginalInput := Lean.Expr.lam
    (Lean.Name.mkSimple "p043_outgoing_original_readback_function") functionCarrier
    (Lean.mkApp (.bvar 0) coeArgs[5]!) Lean.BinderInfo.default
  -- Exact pinned congrArg order: alpha,beta,a1,a2,f,h.
  let functionReadbackValue := Lean.mkAppN
    (Lean.mkConst ``congrArg [functionEqualityLevels.head!, equalityLevels.head!])
    #[functionCarrier, equalityArgs[0]!, linearEqualityArgs[1]!,
      additiveEqualityArgs[2]!, evaluateOriginalInput, wholeFunctionReadback]
  if functionReadbackValue.hasMVar || functionReadbackValue.hasLevelMVar ||
      functionReadbackValue.hasLooseBVars then
    throwError "Original generic function readback term contains unresolved or loose variables"
  observeStage "TERM_READY"
  observeStage "GENERATED_TERM_RETURNED_FOR_ORDINARY_PRIVATE_DEFINITION"
  return functionReadbackValue
p043_full_data_linearity_observe "outgoing_linear_original_function_inferred_private"
private def p043OutgoingOriginalLinearFunctionWholeProof :=
  fun (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
    (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (D26 : GG26Data x d S hS hAb anchor)
    (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) =>
    p043_outgoing_original_function_whole_proof%

p043_full_data_linearity_observe "outgoing_linear_original_function_whole_layout"
run_cmd do
  let .defnInfo info ← Lean.getConstInfo ``p043OutgoingOriginalLinearFunctionWholeProof
    | throwError "Original whole function supplier is not an ordinary private definition"
  let mut rest := info.type
  let mut actualBinders : Array Lean.Json := #[]
  for index in [:64] do
    match rest.consumeMData with
    | .forallE name type value bi =>
      actualBinders := actualBinders.push (Lean.Json.mkObj [
        ("index", Lean.toJson index), ("name", Lean.toJson name.toString),
        ("binder_info", Lean.toJson (reprStr bi)),
        ("type_hash_not_identity_proof", Lean.toJson (toString type.hash))])
      rest := value
    | _ => break
  let rawSnapshot ← match P043OutgoingStoredProofDiagnostic.rawExpressionsSnapshot
      #[("stored_type", info.type), ("stored_body", info.value)] with
    | .ok value => pure value
    | .error message => throwError "{message}"
  pure ()
  unless info.levelParams == [Lean.Name.mkSimple "u"] &&
      !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar &&
      !info.type.hasLooseBVars && !info.value.hasMVar && !info.value.hasLevelMVar &&
      !info.value.hasFVar && !info.value.hasLooseBVars do
    throwError "Original whole function changed its closed type/body/universe layout"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "s"]
  rest := info.type
  for index in [:expectedNames.size] do
    let .forallE name type value bi := rest.consumeMData
      | throwError "Original whole function lost an original binder"
    if index == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Original whole function changed original NeZero n at index3"
    else
      unless name == Lean.Name.mkSimple expectedNames[index]! && bi == Lean.BinderInfo.default do
        throwError "Original whole function changed original binder name/order/kind"
    rest := value
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Original whole function added outer binders/lets or lost its equality"

p043_full_data_linearity_observe "outgoing_linear_original_function_outside_selectors"
private theorem p043OutgoingOriginalLinearFunctionReadback :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
    (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (D26 : GG26Data x d S hS hAb anchor)
    (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29),
    linear x d n S hS hAb anchor hn w pos hR D26 s =
      core x d n S hS hAb anchor hn w pos hR D26 s :=
  @p043OutgoingOriginalLinearFunctionWholeProof.{u}
#print axioms p043OutgoingOriginalLinearFunctionWholeProof
#print axioms p043OutgoingOriginalLinearFunctionReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing

end
end SourceAssemblyPart5

end P043SourceLocalInverseAssemblyPart3

