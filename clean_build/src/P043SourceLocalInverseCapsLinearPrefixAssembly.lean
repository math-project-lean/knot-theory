import P043CapsOriginalConstructorPrefix

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactCapsLinear; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! Linearity and actual selected-chart reading of the two-cap compact column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001.actualTwoCapAttachment_compactSpace
    x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

variable (a b : CapPair x d n S hS hAb anchor hn w D26)

p043_local_caps_observe "linear_original_full_type_readback"
#check (@linear.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (D26 : GG26Data x d S hS hAb anchor),
      CapPair x d n S hS hAb anchor hn w D26 →ₗ[ℝ]
        P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
          (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
          (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)

p043_local_caps_observe "linear_original_function_readback"
set_option backward.do.legacy true in
private theorem p043CompactCapsLinearOriginalApply
    (a : CapPair x d n S hS hAb anchor hn w D26) :
    linear x d n S hS hAb anchor hn w pos hR D26 a =
      core x d n S hS hAb anchor hn w pos hR D26 a.1 a.2 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let observeStage (stage : String) : Lean.Elab.Tactic.TacticM Unit := do
      pure ()
    observeStage "BODY_ENTERED"
    let readbackGoal ← Lean.Elab.Tactic.getMainGoal
    let readbackType ← Lean.instantiateMVars (← readbackGoal.getType)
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
    let .fvar originalPairId := coeArgs[5]!.consumeMData
      | throwError "Original function readback pair is not the original local variable"
    let pairDecl ← originalPairId.getDecl
    let pairType ← Lean.instantiateMVars pairDecl.type
    unless pairDecl.userName == Lean.Name.mkSimple "a" &&
        pairDecl.binderInfo == Lean.BinderInfo.default &&
        pairType.getAppFn.isConstOf ``CapPair && pairType.getAppArgs.size == 11 do
      throwError "Original function readback changed the original CapPair binder"
    let literalMapType := coeArgs[0]!.consumeMData
    unless literalMapType.getAppFn.isConstOf ``LinearMap && literalMapType.getAppArgs.size == 11 do
      throwError "Original function readback changed the actual bundled-map carrier"
    let mapTypeArgs := literalMapType.getAppArgs
    unless mapTypeArgs[0]!.consumeMData.isConstOf ``Real &&
        mapTypeArgs[1]!.consumeMData.isConstOf ``Real &&
        mapTypeArgs[4]!.consumeMData.getAppFn.isConstOf ``RingHom.id &&
        mapTypeArgs[5]!.consumeMData == pairType.consumeMData &&
        coeArgs[1]!.consumeMData == pairType.consumeMData &&
        mapTypeArgs[6]!.consumeMData == equalityArgs[0]!.consumeMData do
      throwError "Original function readback changed a scalar, domain or equality-result carrier"
    unless rightSide.getAppFn.isConstOf ``core && rightSide.getAppArgs.size == 15 do
      throwError "Original function readback lost the exact original core application"
    let coreArgs := rightSide.getAppArgs
    let contextArgs := originalMap.getAppArgs
    for index in [:13] do
      unless coreArgs[index]!.consumeMData == contextArgs[index]!.consumeMData do
        throwError "Original function readback changed an original context or weight argument"
    let pairArgs := pairType.getAppArgs
    let pairContextIndices : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12]
    for index in [:pairContextIndices.size] do
      unless pairArgs[index]!.consumeMData == contextArgs[pairContextIndices[index]!]!.consumeMData do
        throwError "Original function readback changed the CapPair context"
    let pairProjection? : Lean.Expr → Nat → Option Lean.Expr := fun termExpr idx =>
      match termExpr.consumeMData with
      | .proj name field value => if name == ``Prod && field == idx then some value.consumeMData else none
      | otherExpr =>
        if otherExpr.getAppFn.isConstOf (if idx == 0 then ``Prod.fst else ``Prod.snd) &&
            otherExpr.getAppArgs.size == 3 then some otherExpr.getAppArgs.back!.consumeMData else none
    unless pairProjection? coreArgs[13]! 0 == some coeArgs[5]!.consumeMData &&
        pairProjection? coreArgs[14]! 1 == some coeArgs[5]!.consumeMData do
      throwError "Original function readback changed the two ordered projections of the same pair"
    let .const publicMapName publicMapLevels := originalMap.getAppFn.consumeMData
      | throwError "Original function readback lost the public constant universe application"
    let .defnInfo publicMapInfo ← Lean.getConstInfo publicMapName
      | throwError "Original function readback public map is not the original definition"
    let .const actualPrivateMapName actualPrivateMapLevels := publicMapInfo.value.consumeMData
      | throwError "Original public wrapper is not a literal private definition alias"
    unless actualPrivateMapLevels == publicMapInfo.levelParams.map Lean.Level.param &&
        actualPrivateMapName.toString.endsWith ".P043RotationCompactCaps.p043CompactCapsWholeLinear" do
      throwError "Original public wrapper changed its constructor declaration or universe application"
    let .defnInfo privateMapInfo ← Lean.getConstInfo actualPrivateMapName
      | throwError "Actual stored original private constructor definition is unavailable"
    unless publicMapInfo.levelParams == privateMapInfo.levelParams &&
        publicMapLevels.length == privateMapInfo.levelParams.length &&
        publicMapInfo.value.consumeMData ==
          Lean.mkConst privateMapInfo.name (publicMapInfo.levelParams.map Lean.Level.param) do
      throwError "Original function readback public value is not the exact private bundle alias"
    let privateMapBody := privateMapInfo.value.instantiateLevelParams
      privateMapInfo.levelParams publicMapLevels
    let originalConstructor :=
      (Lean.mkAppN privateMapBody contextArgs).headBeta.consumeMData
    let .const mapConstructorName mapConstructorLevels := originalConstructor.getAppFn.consumeMData
      | throwError "Original private bundle body does not expose its actual constructor"
    let mapConstructorArgs := originalConstructor.getAppArgs
    unless mapConstructorName == ``LinearMap.mk && mapConstructorLevels.length == 4 &&
        mapConstructorArgs.size == 13 do
      throwError "Original private bundle changed its exact LinearMap constructor shape"
    let .const literalMapName literalMapLevels := literalMapType.getAppFn.consumeMData
      | throwError "Original function readback map type has no exact universe application"
    unless literalMapName == ``LinearMap && literalMapLevels == mapConstructorLevels do
      throwError "Original private constructor changed the actual map type universes"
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
    -- The qualified prefix object exposes exactly these seven stored proof aliases.
    -- Inspect only the observed aliases; all supplied constructor fields stay literal.
    let observedProofs : Array (String × Lean.Name) := #[
      ("_proof_1", ``smulCommClass_self),
      ("_proof_2", ``KnotHolonomy.FullContracts20261013.ASDAdjoint.fiberFiniteDimensional),
      ("_proof_3", ``KnotHolonomy.FullContracts20261013.ASDAdjoint.fiberCompleteSpace),
      ("_proof_4", ``smulCommClass_self),
      ("_proof_5", ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingAtlas.charts_cover),
      ("_proof_6", ``IsScalarTower.left),
      ("_proof_7", ``smulCommClass_self)]
    -- Capture every observed alias before any guessed layout validation.
    for (suffix, _) in observedProofs do
      let proofName := Lean.Name.str privateMapInfo.name suffix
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
      for index in [6:11] do
        todo := todo.push (mapConstructorArgs[index]!, 0, index)
      let mut seen : Array (Lean.ExprStructMap Bool) := Array.replicate 128 {}
      let mut occurrences : Array Lean.Json := #[]
      let mut visits : Nat := 0
      for _ in [:250000] do
        if todo.isEmpty then break
        let (value, depth, index) := todo.back!
        todo := todo.pop
        unless depth < seen.size do
          throwError "Observed proof occurrence diagnostic exceeded binder depth128"
        let key := Lean.ExprStructEq.mk value
        let seenAtDepth : Lean.ExprStructMap Bool := seen[depth]!
        if (seenAtDepth[key]?).isSome then continue
        seen := seen.set! depth (seenAtDepth.insert key true)
        visits := visits + 1
        let term := value.consumeMData
        if term.getAppFn.consumeMData.isConstOf proofName then
          let .const _ levels := term.getAppFn.consumeMData
            | throwError "Observed proof occurrence lost its actual constant levels"
          let label := "occurrence_" ++ toString occurrences.size
          let args := term.getAppArgs
          expressions := expressions.push (label, term)
          let mut argumentRows : Array Lean.Json := #[]
          for argIndex in [:args.size] do
            let argumentLabel := label ++ "_argument_" ++ toString argIndex
            expressions := expressions.push (argumentLabel, args[argIndex]!)
            argumentRows := argumentRows.push (Lean.Json.mkObj [
              ("argument_index", Lean.toJson argIndex),
              ("expression_label", Lean.toJson argumentLabel),
              ("summary", describeExpr args[argIndex]!)])
            todo := todo.push (args[argIndex]!, depth, index)
          occurrences := occurrences.push (Lean.Json.mkObj [
            ("expression_label", Lean.toJson label),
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
        throwError "Observed proof occurrence diagnostic exceeded250000 unique visits"
      pure ()
    let mut checkedProofAliases : Array (Lean.Name × List Lean.Name × Lean.Expr) := #[]
    let mut proofAliasRows : Array Lean.Json := #[]
    for (suffix, expectedSupplier) in observedProofs do
      let proofName := Lean.Name.str privateMapInfo.name suffix
      let proofInfo ← Lean.getConstInfo proofName
      let (proofValue, declarationKind) ← match proofInfo with
        | .thmInfo info => pure (info.value, "theorem")
        | .defnInfo info => pure (info.value, "definition")
        | _ => throwError "Observed generated proof alias is not a stored proved declaration"
      unless proofInfo.levelParams.length == publicMapLevels.length &&
          !proofInfo.type.hasMVar && !proofInfo.type.hasLevelMVar &&
          !proofInfo.type.hasFVar && !proofInfo.type.hasLooseBVars &&
          !proofValue.hasMVar && !proofValue.hasLevelMVar &&
          !proofValue.hasFVar && !proofValue.hasLooseBVars do
        throwError "Observed generated proof alias changed its closed universe/type/body layout"
      unless ← Lean.Meta.isProp proofInfo.type do
        throwError "Observed generated alias is not proof-valued"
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
        throwError "Observed generated proof alias has a different actual original supplier body"
      for usedName in proofValue.getUsedConstants do
        for (otherSuffix, _) in observedProofs do
          unless usedName != Lean.Name.str privateMapInfo.name otherSuffix do
            throwError "Observed proof alias unexpectedly depends on another expanded proof alias"
      pure ()
      checkedProofAliases := checkedProofAliases.push (proofName, proofInfo.levelParams, proofValue)
      proofAliasRows := proofAliasRows.push (Lean.Json.mkObj [
        ("name", Lean.toJson proofName.toString),
        ("actual_original_supplier", Lean.toJson expectedSupplier.toString),
        ("proof_valued_checked", Lean.toJson true),
        ("body_lambda_count", Lean.toJson proofBinders.size)])
    unless checkedProofAliases.size == 7 do
      throwError "Observed generated proof alias validation count changed"
    let expandNamedOriginalProofs (value : Lean.Expr) : Lean.Expr :=
      Lean.Expr.replace (fun term =>
        match term.getAppFn.consumeMData with
        | .const name levels =>
          match checkedProofAliases.find? (fun entry => entry.1 == name) with
          | some (_, parameters, body) =>
            if parameters.length == levels.length && levels == publicMapLevels then
              some ((Lean.mkAppN (body.instantiateLevelParams parameters levels)
                term.getAppArgs).headBeta)
            else none
          | none => none
        | _ => none) value
    let mut normalizedArgumentRows : Array Lean.Json := #[]
    let mut unobservedDifferences : Array Nat := #[]
    let mut remainingDifferences : Array Nat := #[]
    for index in [:11] do
      let actual := mapConstructorArgs[index]!
      let literal := mapTypeArgs[index]!
      let rawEqual := actual.consumeMData == literal.consumeMData
      let observedDifference := (#[6, 7, 8, 9, 10] : Array Nat).contains index
      unless rawEqual || observedDifference do
        unobservedDifferences := unobservedDifferences.push index
      let comparisonView := if rawEqual then actual else expandNamedOriginalProofs actual
      let comparisonEqual := comparisonView.consumeMData == literal.consumeMData
      unless comparisonEqual do remainingDifferences := remainingDifferences.push index
      normalizedArgumentRows := normalizedArgumentRows.push (Lean.Json.mkObj [
        ("argument_index", Lean.toJson index), ("raw_equal", Lean.toJson rawEqual),
        ("named_proof_comparison_equal", Lean.toJson comparisonEqual),
        ("first_structural_difference", (firstDifferent 96 "root" comparisonView literal).getD Lean.Json.null),
        ("actual_constructor_argument_replaced", Lean.toJson false)])
    pure ()
    unless unobservedDifferences.isEmpty do
      throwError "Original constructor changed unobserved scalar or domain arguments at {unobservedDifferences}"
    unless remainingDifferences.isEmpty do
      throwError "Original constructor arguments remain different after exact named proof expansions at {remainingDifferences}"
    let originalAddConstructor := mapConstructorArgs[11]!.headBeta.consumeMData
    let .const addConstructorName addConstructorLevels := originalAddConstructor.getAppFn.consumeMData
      | throwError "Original additive field does not expose its actual constructor"
    let addConstructorArgs := originalAddConstructor.getAppArgs
    unless addConstructorName == ``AddHom.mk && addConstructorLevels.length == 2 &&
        addConstructorArgs.size == 6 &&
        addConstructorArgs[0]!.consumeMData == mapTypeArgs[5]!.consumeMData &&
        (expandNamedOriginalProofs addConstructorArgs[1]!).consumeMData == mapTypeArgs[6]!.consumeMData do
      throwError "Original additive constructor changed its exact carriers or fields"
    let actualFunctionAtPair :=
      (Lean.mkApp addConstructorArgs[4]! coeArgs[5]!).headBeta.consumeMData
    unless actualFunctionAtPair.getAppFn.isConstOf ``core &&
        actualFunctionAtPair.getAppArgs.size == 15 do
      throwError "Original constructor function is not the exact original core application"
    let actualFunctionArgs := actualFunctionAtPair.getAppArgs
    for index in [:13] do
      unless actualFunctionArgs[index]!.consumeMData == contextArgs[index]!.consumeMData do
        throwError "Original constructor function changed an actual context or weight argument"
    unless pairProjection? actualFunctionArgs[13]! 0 == some coeArgs[5]!.consumeMData &&
        pairProjection? actualFunctionArgs[14]! 1 == some coeArgs[5]!.consumeMData do
      throwError "Original constructor function changed the ordered projections of the original pair"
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
    unless functionDomain.consumeMData == pairType.consumeMData &&
        !functionCodomain.hasLooseBVars &&
        (expandNamedOriginalProofs functionCodomain).consumeMData == equalityArgs[0]!.consumeMData do
      throwError "Generic constructor function readback changed the original domain or target"
    observeStage "GENERIC_TYPES_READ"
    -- Exact pinned Eq.trans order: alpha,a,b,c,h1,h2.
    let wholeFunctionReadback := Lean.mkAppN (Lean.mkConst ``Eq.trans functionEqualityLevels)
      #[functionCarrier, linearEqualityArgs[1]!, linearEqualityArgs[2]!,
        additiveEqualityArgs[2]!, linearReadback, additiveReadback]
    let evaluateOriginalPair := Lean.Expr.lam
      (Lean.Name.mkSimple "p043_original_readback_function") functionCarrier
      (Lean.mkApp (.bvar 0) coeArgs[5]!) Lean.BinderInfo.default
    -- Exact pinned congrArg order: alpha,beta,a1,a2,f,h.
    let functionReadbackValue := Lean.mkAppN
      (Lean.mkConst ``congrArg [functionEqualityLevels.head!, equalityLevels.head!])
      #[functionCarrier, equalityArgs[0]!, linearEqualityArgs[1]!,
        additiveEqualityArgs[2]!, evaluateOriginalPair, wholeFunctionReadback]
    if functionReadbackValue.hasMVar || functionReadbackValue.hasLevelMVar ||
        functionReadbackValue.hasLooseBVars then
      throwError "Original generic function readback term contains unresolved or loose variables"
    observeStage "TERM_READY"
    Lean.Elab.Tactic.closeMainGoal
      (Lean.Name.mkSimple "p043_original_generic_function_readback") functionReadbackValue
    observeStage "CHECKED_ASSIGNMENT_RETURNED"
#print axioms p043CompactCapsLinearOriginalApply

#print axioms linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps

end
end SourceAssemblyPart7

end P043SourceLocalInverseAssemblyPart1
