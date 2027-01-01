import P043SourceLocalInverseCoreReadPrefixAssembly

set_option linter.unusedSectionVars false


/-! Original closed Local Parts7–11; mathematical source bytes are preserved. -/
namespace P043CapsLiteralModuleDiagnostic
private def nameJson : Lean.Name → Lean.Json
  | .anonymous => Lean.Json.mkObj [("tag", Lean.toJson "anonymous")]
  | .str p s => Lean.Json.mkObj [("tag", Lean.toJson "str"),
      ("prefix", nameJson p), ("value", Lean.toJson s)]
  | .num p n => Lean.Json.mkObj [("tag", Lean.toJson "num"),
      ("prefix", nameJson p), ("value", Lean.toJson n)]
private def levelJson : Lean.Level → Lean.Json
  | .zero => Lean.Json.mkObj [("tag", Lean.toJson "zero")]
  | .succ a => Lean.Json.mkObj [("tag", Lean.toJson "succ"), ("arg", levelJson a)]
  | .max a b => Lean.Json.mkObj [("tag", Lean.toJson "max"),
      ("left", levelJson a), ("right", levelJson b)]
  | .imax a b => Lean.Json.mkObj [("tag", Lean.toJson "imax"),
      ("left", levelJson a), ("right", levelJson b)]
  | .param n => Lean.Json.mkObj [("tag", Lean.toJson "param"), ("name", nameJson n)]
  | .mvar id => Lean.Json.mkObj [("tag", Lean.toJson "mvar"), ("name", nameJson id.name)]
private def binderJson : Lean.BinderInfo → Lean.Json := fun bi => Lean.toJson (match bi with
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit")
private def exprDag (exprNode : Lean.Expr) (memo : Lean.ExprStructMap Nat)
    (nodes : Array Lean.Json) : Except String (Nat × Lean.ExprStructMap Nat × Array Lean.Json) :=
  if let some id := memo[Lean.ExprStructEq.mk exprNode]? then
    .ok (id, memo, nodes)
  else do
    if nodes.size ≥ 150000 then throw "Literal original type diagnostic exceeded 150000 DAG nodes"
    let (node, memo, nodes) ← match exprNode with
      | .bvar i => pure (Lean.Json.mkObj [("tag", Lean.toJson "bvar"), ("index", Lean.toJson i)], memo, nodes)
      | .fvar id => pure (Lean.Json.mkObj [("tag", Lean.toJson "fvar"), ("name", nameJson id.name)], memo, nodes)
      | .mvar id => pure (Lean.Json.mkObj [("tag", Lean.toJson "mvar"), ("name", nameJson id.name)], memo, nodes)
      | .sort l => pure (Lean.Json.mkObj [("tag", Lean.toJson "sort"), ("level", levelJson l)], memo, nodes)
      | .const n ls => pure (Lean.Json.mkObj [("tag", Lean.toJson "const"),
          ("name", nameJson n), ("display_name", Lean.toJson n.toString),
          ("levels", Lean.Json.arr (ls.toArray.map levelJson))], memo, nodes)
      | .app f a => do
        let (fi, memo, nodes) ← exprDag f memo nodes
        let (ai, memo, nodes) ← exprDag a memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "app"), ("fn", Lean.toJson fi),
          ("arg", Lean.toJson ai)], memo, nodes)
      | .lam n t b bi => do
        let (ti, memo, nodes) ← exprDag t memo nodes
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "lam"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("binder_info", binderJson bi),
          ("type", Lean.toJson ti), ("body", Lean.toJson biNode)], memo, nodes)
      | .forallE n t b bi => do
        let (ti, memo, nodes) ← exprDag t memo nodes
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "forallE"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("binder_info", binderJson bi),
          ("type", Lean.toJson ti), ("body", Lean.toJson biNode)], memo, nodes)
      | .letE n t v b nonDep => do
        let (ti, memo, nodes) ← exprDag t memo nodes
        let (vi, memo, nodes) ← exprDag v memo nodes
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "letE"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("type", Lean.toJson ti),
          ("value", Lean.toJson vi), ("body", Lean.toJson biNode),
          ("non_dependent", Lean.toJson nonDep)], memo, nodes)
      | .lit (.natVal n) => pure (Lean.Json.mkObj [("tag", Lean.toJson "litNat"),
          ("value", Lean.toJson n)], memo, nodes)
      | .lit (.strVal s) => pure (Lean.Json.mkObj [("tag", Lean.toJson "litString"),
          ("value", Lean.toJson s)], memo, nodes)
      | .mdata _ b => do
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "mdata"),
          ("metadata_payload_omitted_not_semantic_identity", Lean.toJson true),
          ("body", Lean.toJson biNode)], memo, nodes)
      | .proj n i b => do
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "proj"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("index", Lean.toJson i),
          ("body", Lean.toJson biNode)], memo, nodes)
    if nodes.size ≥ 150000 then throw "Literal original type diagnostic exceeded 150000 DAG nodes"
    let id := nodes.size
    pure (id, memo.insert (Lean.ExprStructEq.mk exprNode) id, nodes.push node)
termination_by structural exprNode

def binderInventory (fullType : Lean.Expr) : Lean.Json := Id.run do
  let mut rest := fullType
  let mut rows : Array Lean.Json := #[]
  for idx in [:13] do
    match rest.consumeMData with
    | .forallE name _ body bi =>
      rows := rows.push (Lean.Json.mkObj [
        ("index", Lean.toJson idx), ("raw_name", nameJson name),
        ("raw_display_name", Lean.toJson name.toString),
        ("macro_scope_erased_name", nameJson name.eraseMacroScopes),
        ("comparison_display_name", Lean.toJson name.eraseMacroScopes.toString),
        ("binder_info", binderJson bi)])
      rest := body
    | _ =>
      rows := rows.push (Lean.Json.mkObj [("index", Lean.toJson idx),
        ("expected_forall_missing", Lean.toJson true)])
  return Lean.Json.mkObj [
    ("rows", Lean.Json.arr rows), ("row_limit", Lean.toJson (13 : Nat)),
    ("comparison_mode", Lean.toJson "eraseMacroScopes_on_binder_name_only"),
    ("original_expr_transformed", Lean.toJson false), ("formal_pass", Lean.toJson false)]

def snapshot (fullType : Lean.Expr) : Except String Lean.Json := do
  if fullType.hasMVar || fullType.hasLevelMVar || fullType.hasFVar || fullType.hasLooseBVars then
    throw "Literal original type diagnostic contains unresolved/free variables"
  let expected : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26"]
  let mut rest := fullType
  let mut binders : Array Lean.Json := #[]
  for idx in [:expected.size] do
    let .forallE name type body bi := rest.consumeMData
      | throw "Literal original type diagnostic lost an original binder"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throw "Literal original type diagnostic changed NeZero n"
    else
      unless name.eraseMacroScopes == Lean.Name.mkSimple expected[idx]! && bi == Lean.BinderInfo.default do
        throw ("Literal original type diagnostic changed original binder order/kind at index " ++
          toString idx ++ ", raw=" ++ name.toString ++ ", compared=" ++
          name.eraseMacroScopes.toString ++ ", binder=" ++ (binderJson bi).compress)
    binders := binders.push (Lean.Json.mkObj [("name", Lean.toJson name.toString),
      ("binder_info", binderJson bi)])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``LinearMap && result.getAppArgs.size == 11 do
    throw "Literal original type diagnostic is not the original LinearMap application"
  let args := result.getAppArgs
  unless args[0]!.consumeMData.isConstOf ``Real && args[1]!.consumeMData.isConstOf ``Real &&
      args[4]!.consumeMData.getAppFn.isConstOf ``RingHom.id do
    throw "Literal original type diagnostic changed real identity scalar homomorphism"
  let (root, memo, nodes) ← exprDag fullType {} #[]
  let mut rows : Array Lean.Json := #[]
  for idx in [:args.size] do
    let expr := args[idx]!
    let some id := memo[Lean.ExprStructEq.mk expr]?
      | throw "Literal original type diagnostic lost an argument DAG root"
    let headName := match expr.getAppFn.consumeMData with
      | .const name _ => name.toString
      | _ => "NON_CONSTANT_HEAD"
    rows := rows.push (Lean.Json.mkObj [("argument", Lean.toJson idx),
      ("node", Lean.toJson id), ("raw_hash_not_identity_proof", Lean.toJson (toString expr.hash)),
      ("head_constant", Lean.toJson headName),
      ("application_arity", Lean.toJson expr.getAppArgs.size)])
  pure (Lean.Json.mkObj [("original_full_forall_root", Lean.toJson root),
    ("original_binder_count", Lean.toJson binders.size), ("binders", Lean.Json.arr binders),
    ("linear_map_arguments", Lean.Json.arr rows), ("domain_module_argument", Lean.toJson (9 : Nat)),
    ("target_module_argument", Lean.toJson (10 : Nat)), ("node_count", Lean.toJson nodes.size),
    ("node_limit", Lean.toJson (150000 : Nat)), ("nodes", Lean.Json.arr nodes),
    ("literal_type_only_not_inferred_current_bundle_arguments", Lean.toJson true),
    ("metadata_payloads_omitted", Lean.toJson true), ("no_definitional_identity_or_formal_pass_claim", Lean.toJson true)])

def storedStageSnapshot (name : Lean.Name) (fullType : Lean.Expr) : Except String Lean.Json := do
  if fullType.hasMVar || fullType.hasLevelMVar || fullType.hasFVar || fullType.hasLooseBVars then
    throw "Current-run declaration type diagnostic contains unresolved/free variables"
  let (root, _, nodes) ← exprDag fullType {} #[]
  pure (Lean.Json.mkObj [("declaration", Lean.toJson name.toString),
    ("stored_type_root", Lean.toJson root), ("node_count", Lean.toJson nodes.size),
    ("node_limit", Lean.toJson (150000 : Nat)), ("nodes", Lean.Json.arr nodes),
    ("current_run_completed_declaration_only_not_qualified_module_object", Lean.toJson true),
    ("metadata_payloads_omitted", Lean.toJson true), ("formal_pass", Lean.toJson false)])

def rawExpressionsSnapshot (entries : Array (String × Lean.Expr)) : Except String Lean.Json := do
  let mut memo : Lean.ExprStructMap Nat := {}
  let mut nodes : Array Lean.Json := #[]
  let mut roots : Array Lean.Json := #[]
  for (label, value) in entries do
    let (root, nextMemo, nextNodes) ← exprDag value memo nodes
    memo := nextMemo
    nodes := nextNodes
    roots := roots.push (Lean.Json.mkObj [
      ("label", Lean.toJson label), ("root", Lean.toJson root),
      ("has_mvar", Lean.toJson value.hasMVar),
      ("has_level_mvar", Lean.toJson value.hasLevelMVar),
      ("has_fvar", Lean.toJson value.hasFVar),
      ("has_loose_bvar", Lean.toJson value.hasLooseBVars)])
  pure (Lean.Json.mkObj [
    ("roots", Lean.Json.arr roots), ("nodes", Lean.Json.arr nodes),
    ("node_count", Lean.toJson nodes.size), ("node_limit", Lean.toJson (150000 : Nat)),
    ("metadata_payloads_omitted", Lean.toJson true),
    ("open_expressions_are_read_only_diagnostic_data", Lean.toJson true),
    ("formal_pass", Lean.toJson false)])

end P043CapsLiteralModuleDiagnostic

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

p043_local_caps_observe "core_add_whole_original_private"
private def p043CompactCapsWholeCoreAddProof :=
  show (_ : Prop) from
    P043RotationSelectedCore.eq_add_of_read x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
    (core x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
    (core x d n S hS hAb anchor hn w pos hR D26 b.1 b.2)
    (core x d n S hS hAb anchor hn w pos hR D26 (a+b).1 (a+b).2) (by
      intro i z hz v
      have hsum := core_read x d n S hS hAb anchor hn w pos hR D26 (a+b) i z hz v
      have ha := core_read x d n S hS hAb anchor hn w pos hR D26 a i z hz v
      have hb := core_read x d n S hS hAb anchor hn w pos hR D26 b i z hz v
      have hone := congrArg (fun L : E4→L[ℝ]AdjointModel=>L (v 0))
        (one_add x d n S hS hAb anchor hn w pos hR D26 a b (w.Q.D7.charts.finite.index i) z)
      exact hsum.trans
        (hone.trans (congrArg₂ (fun (left right : AdjointModel) => left+right) ha hb).symm)
      )

p043_local_caps_observe "core_add_whole_public"
theorem core_add :
    p043_local_caps_whole_type% (@p043CompactCapsWholeCoreAddProof.{u}) :=
  @p043CompactCapsWholeCoreAddProof.{u}

p043_local_caps_observe "core_add_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CompactCapsWholeCoreAddProof
  let aliasInfo ← Lean.getConstInfo ``core_add
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original cap core add must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Whole cap core add changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Whole cap core add value is not the unapplied private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "a", "b"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Whole cap core add has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Whole cap core add changed the original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Whole cap core add changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Whole cap core add result is not the complete equality"
  let pairProjection? : Lean.Expr → Nat → Option Lean.Expr := fun termExpr idx =>
    match termExpr.consumeMData with
    | .proj name field value => if name == ``Prod && field == idx then some value.consumeMData else none
    | otherExpr =>
      if otherExpr.getAppFn.isConstOf (if idx == 0 then ``Prod.fst else ``Prod.snd) &&
          otherExpr.getAppArgs.size == 3 then some otherExpr.getAppArgs.back!.consumeMData else none
  let originalCorePair? : Lean.Expr → Option Lean.Expr := fun termExpr => Id.run do
    if !termExpr.getAppFn.isConstOf ``core then return none
    let args := termExpr.getAppArgs
    if args.size != 15 then return none
    for idx in [:13] do
      if args[idx]!.consumeMData != Lean.Expr.bvar (14 - idx) then return none
    let some first := pairProjection? args[13]! 0 | return none
    let some second := pairProjection? args[14]! 1 | return none
    if first != second then return none
    return some first
  let lhs := result.getAppArgs[1]!.consumeMData
  let rhs := result.getAppArgs[2]!.consumeMData
  let some sumPair := originalCorePair? lhs
    | throwError "Whole cap core add lost the original left core and arguments"
  unless sumPair.getAppFn.isConstOf ``HAdd.hAdd && sumPair.getAppArgs.size == 6 &&
      sumPair.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 1 &&
      sumPair.getAppArgs[5]!.consumeMData == Lean.Expr.bvar 0 do
    throwError "Whole cap core add lost the original ordered cap sum a+b"
  unless rhs.getAppFn.isConstOf ``HAdd.hAdd && rhs.getAppArgs.size == 6 do
    throwError "Whole cap core add lost the original right-hand core addition"
  unless originalCorePair? rhs.getAppArgs[4]! == some (Lean.Expr.bvar 1) &&
      originalCorePair? rhs.getAppArgs[5]! == some (Lean.Expr.bvar 0) do
    throwError "Whole cap core add changed the original a/b core arguments or order"
  pure ()

p043_local_caps_observe "core_add_original_full_type_readback"
#check (core_add x d n S hS hAb anchor hn w pos hR D26 a b :
    core x d n S hS hAb anchor hn w pos hR D26 (a+b).1 (a+b).2=
      core x d n S hS hAb anchor hn w pos hR D26 a.1 a.2+
      core x d n S hS hAb anchor hn w pos hR D26 b.1 b.2)
#print axioms p043CompactCapsWholeCoreAddProof
#print axioms core_add

/- Reuse the exact original CapPair scalar dictionary already qualified by the source-linearity helper. -/
attribute [local instance] p043OriginalCapPairSMul

/- Reuse the exact original selected-Core output scalar dictionary from its qualified supplier. -/
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

p043_local_caps_observe "core_smul_whole_original_private"
private def p043CompactCapsWholeCoreSMulProof (c : ℝ) :=
  show (_ : Prop) from
    P043RotationSelectedCore.eq_smul_of_read x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 c
    (core x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
    (core x d n S hS hAb anchor hn w pos hR D26 (c•a).1 (c•a).2) (by
      intro i z hz v
      have hscaled := core_read x d n S hS hAb anchor hn w pos hR D26 (c•a) i z hz v
      have ha := core_read x d n S hS hAb anchor hn w pos hR D26 a i z hz v
      have hone := congrArg (fun L : E4→L[ℝ]AdjointModel=>L (v 0))
        (one_smul x d n S hS hAb anchor hn w pos hR D26 a c (w.Q.D7.charts.finite.index i) z)
      exact hscaled.trans
        (hone.trans (congrArg (fun left : AdjointModel => c•left) ha).symm)
      )

p043_local_caps_observe "core_smul_whole_public"
theorem core_smul :
    p043_local_caps_whole_type% (@p043CompactCapsWholeCoreSMulProof.{u}) :=
  @p043CompactCapsWholeCoreSMulProof.{u}

p043_local_caps_observe "core_smul_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CompactCapsWholeCoreSMulProof
  let aliasInfo ← Lean.getConstInfo ``core_smul
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original cap core smul must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Whole cap core smul changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Whole cap core smul value is not the unapplied private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "a", "c"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Whole cap core smul has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Whole cap core smul changed the original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Whole cap core smul changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Whole cap core smul result is not the complete equality"
  let pairProjection? : Lean.Expr → Nat → Option Lean.Expr := fun termExpr idx =>
    match termExpr.consumeMData with
    | .proj name field value => if name == ``Prod && field == idx then some value.consumeMData else none
    | otherExpr =>
      if otherExpr.getAppFn.isConstOf (if idx == 0 then ``Prod.fst else ``Prod.snd) &&
          otherExpr.getAppArgs.size == 3 then some otherExpr.getAppArgs.back!.consumeMData else none
  let originalCorePair? : Lean.Expr → Option Lean.Expr := fun termExpr => Id.run do
    if !termExpr.getAppFn.isConstOf ``core then return none
    let args := termExpr.getAppArgs
    if args.size != 15 then return none
    for idx in [:13] do
      if args[idx]!.consumeMData != Lean.Expr.bvar (14 - idx) then return none
    let some first := pairProjection? args[13]! 0 | return none
    let some second := pairProjection? args[14]! 1 | return none
    if first != second then return none
    return some first
  let lhs := result.getAppArgs[1]!.consumeMData
  let rhs := result.getAppArgs[2]!.consumeMData
  let some scaledPair := originalCorePair? lhs
    | throwError "Whole cap core smul lost the original left core and arguments"
  unless scaledPair.getAppFn.isConstOf ``HSMul.hSMul && scaledPair.getAppArgs.size == 6 &&
      scaledPair.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 0 &&
      scaledPair.getAppArgs[5]!.consumeMData == Lean.Expr.bvar 1 do
    throwError "Whole cap core smul lost the original cap action c smul a"
  let wrapper := scaledPair.getAppArgs[3]!.consumeMData
  unless wrapper.getAppFn.isConstOf ``instHSMul && wrapper.getAppArgs.size == 3 do
    throwError "Whole cap core smul changed the original heterogeneous scalar wrapper"
  let dictionary := wrapper.getAppArgs.back!.consumeMData
  let dictionaryArgs := dictionary.getAppArgs
  unless dictionary.getAppFn.isConstOf ``p043OriginalCapPairSMul && dictionaryArgs.size == 11 do
    throwError "Whole cap core smul lost the exact original CapPair scalar dictionary"
  let expectedDictionaryBVars : Array Nat := #[14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 2]
  for idx in [:expectedDictionaryBVars.size] do
    unless dictionaryArgs[idx]!.consumeMData == Lean.Expr.bvar expectedDictionaryBVars[idx]! do
      throwError "Whole cap core smul changed an original scalar dictionary argument"
  unless rhs.getAppFn.isConstOf ``HSMul.hSMul && rhs.getAppArgs.size == 6 &&
      rhs.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 0 do
    throwError "Whole cap core smul lost the original right-hand scalar action"
  unless originalCorePair? rhs.getAppArgs[5]! == some (Lean.Expr.bvar 1) do
    throwError "Whole cap core smul changed the original base cap pair on the right"
  pure ()

p043_local_caps_observe "core_smul_original_full_type_readback"
#check (@core_smul.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (D26 : GG26Data x d S hS hAb anchor)
      (a : CapPair x d n S hS hAb anchor hn w D26) (c : ℝ),
      core x d n S hS hAb anchor hn w pos hR D26 (c•a).1 (c•a).2=
        c•core x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
#print axioms p043CompactCapsWholeCoreSMulProof
#print axioms core_smul

/- Read-only diagnostic of the exact original public forall type. It does not
change an action or construct a replacement Module. The complete required
module check and original literal/value guards below remain unchanged. -/
p043_local_caps_observe "linear_original_literal_module_diagnostic"
run_cmd Lean.Elab.Command.liftTermElabM do
  pure ()
  let existingLevelNames ← Lean.Elab.Term.getLevelNames
  let some originalU := existingLevelNames.find? (fun name => name == Lean.Name.mkSimple "u")
    | throwError "Literal diagnostic lost the original section universe u"
  let uLevel : Lean.TSyntax `level := ⟨(Lean.mkIdent originalU).raw⟩
  let observeDiagnostic (phase : String) : Lean.Elab.Term.TermElabM Unit := do
    pure ()
  observeDiagnostic "BEFORE_ELAB_TYPE"
  let originalType ← Lean.Elab.Term.elabType (← `(term|
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{$uLevel} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (D26 : GG26Data x d S hS hAb anchor),
      CapPair x d n S hS hAb anchor hn w D26 →ₗ[ℝ]
        P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
          (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
          (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29))
  observeDiagnostic "ELAB_TYPE_RETURNED"
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  observeDiagnostic "SYNTHETIC_MVARS_RETURNED"
  let originalType ← Lean.instantiateMVars originalType
  observeDiagnostic "INSTANTIATE_MVARS_RETURNED"
  pure ()
  let payload ← match P043CapsLiteralModuleDiagnostic.snapshot originalType with
    | .ok value => pure value
    | .error message => throwError "{message}"
  observeDiagnostic "SNAPSHOT_RETURNED"
  pure ()

/- Existing ordinary Mathlib constructors bundle the unchanged actual function
and already checked add/scalar laws.  The public literal type and original
function are checked below; no action or Module instance is defined here. -/
section
p043_local_caps_observe "linear_whole_original_private"
private def p043CompactCapsWholeLinear :
    CapPair x d n S hS hAb anchor hn w D26 →ₗ[ℝ]
      P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goalType ← Lean.instantiateMVars (← goal.getType)
    if goalType.hasMVar || goalType.hasLevelMVar || goalType.hasLooseBVars then
      throwError "Original constructor goal contains unresolved or loose variables"
    let .const mapName mapLevels := goalType.getAppFn.consumeMData
      | throwError "Original constructor goal is not a literal LinearMap application"
    let mapArgs := goalType.getAppArgs
    unless mapName == ``LinearMap && mapArgs.size == 11 && mapLevels.length == 4 do
      throwError "Original constructor goal changed its exact LinearMap arity or universe list"
    unless mapArgs[0]!.consumeMData.isConstOf ``Real &&
        mapArgs[1]!.consumeMData.isConstOf ``Real &&
        mapArgs[4]!.consumeMData.getAppFn.isConstOf ``RingHom.id do
      throwError "Original constructor goal changed its real identity scalar homomorphism"
    let domain := mapArgs[5]!
    let .const pairName pairLevels := domain.getAppFn.consumeMData
      | throwError "Original constructor lost its actual CapPair domain"
    let pairArgs := domain.getAppArgs
    unless pairName == ``CapPair && pairArgs.size == 11 && pairLevels.length == 1 do
      throwError "Original constructor changed the actual CapPair arguments or universes"
    let lctx ← Lean.getLCtx
    let mut positions : Array Lean.Expr := #[]
    let mut reductions : Array Lean.Expr := #[]
    for decl in lctx do
      if decl.userName == Lean.Name.mkSimple "pos" then
        positions := positions.push decl.toExpr
      if decl.userName == Lean.Name.mkSimple "hR" then
        reductions := reductions.push decl.toExpr
    unless positions.size == 1 && reductions.size == 1 do
      throwError "Original constructor lost the unique original pos or hR local declaration"
    let originalArgs := pairArgs.extract 0 10 ++ #[positions[0]!, reductions[0]!, pairArgs[10]!]
    let expectedNames : Array String :=
      #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26"]
    unless originalArgs.size == expectedNames.size do
      throwError "Original constructor changed the original thirteen argument sequence"
    for idx in [:originalArgs.size] do
      let .fvar fid := originalArgs[idx]!.consumeMData
        | throwError "Original constructor arguments must be the original local variables"
      let decl ← fid.getDecl
      if idx == 3 then
        unless decl.binderInfo == Lean.BinderInfo.instImplicit &&
            decl.type.getAppFn.isConstOf ``NeZero && decl.type.getAppArgs.size == 3 &&
            decl.type.getAppArgs.back! == originalArgs[2]! do
          throwError "Original constructor changed the original NeZero n instance"
      else
        unless decl.userName == Lean.Name.mkSimple expectedNames[idx]! &&
            decl.binderInfo == Lean.BinderInfo.default do
          throwError "Original constructor changed a local parameter name, order or binder kind"
    let coreInfo ← Lean.getConstInfo ``core
    let addInfo ← Lean.getConstInfo ``core_add
    let scalarInfo ← Lean.getConstInfo ``core_smul
    unless coreInfo.levelParams.length == 1 && addInfo.levelParams.length == 1 &&
        scalarInfo.levelParams.length == 1 do
      throwError "Original constructor supplier universe arity changed"
    match coreInfo, addInfo, scalarInfo with
    | .defnInfo _, .thmInfo _, .thmInfo _ => pure ()
    | _, _, _ => throwError "Original constructor requires the original definition and two theorems"
    let f := Lean.Expr.lam (Lean.Name.mkSimple "a") domain
      (Lean.mkAppN (Lean.mkConst coreInfo.name pairLevels)
        (originalArgs ++ #[Lean.Expr.proj ``Prod 0 (Lean.Expr.bvar 0),
                          Lean.Expr.proj ``Prod 1 (Lean.Expr.bvar 0)])) Lean.BinderInfo.default
    let hAdd := Lean.mkAppN (Lean.mkConst addInfo.name pairLevels) originalArgs
    let hSmul := Lean.Expr.lam (Lean.Name.mkSimple "c") (Lean.mkConst ``Real)
      (Lean.Expr.lam (Lean.Name.mkSimple "a") domain
        (Lean.mkAppN (Lean.mkConst scalarInfo.name pairLevels)
          (originalArgs ++ #[Lean.Expr.bvar 0, Lean.Expr.bvar 1])) Lean.BinderInfo.default)
      Lean.BinderInfo.default
    let .ctorInfo mapCtor ← Lean.getConstInfo ``LinearMap.mk
      | throwError "Original LinearMap constructor is not a stored constructor"
    let mapTypeInfo ← Lean.getConstInfo ``LinearMap
    unless mapCtor.induct == ``LinearMap && mapCtor.numParams == 11 && mapCtor.numFields == 2 &&
        mapCtor.levelParams == mapTypeInfo.levelParams do
      throwError "Original LinearMap constructor layout changed"
    let mut fieldTypes := mapCtor.type.instantiateLevelParams mapCtor.levelParams mapLevels
    for arg in mapArgs do
      let .forallE _ _ body _ := fieldTypes.consumeMData
        | throwError "Original LinearMap constructor lost a literal parameter"
      fieldTypes := body.instantiate1 arg
    let .forallE _ addHomType _ _ := fieldTypes.consumeMData
      | throwError "Original LinearMap constructor lost its AddHom field"
    let .const addHomName addHomLevels := addHomType.getAppFn.consumeMData
      | throwError "Original first LinearMap field is not an AddHom"
    let addHomArgs := addHomType.getAppArgs
    unless addHomName == ``AddHom && addHomArgs.size == 4 && addHomLevels.length == 2 &&
        addHomArgs[0]! == mapArgs[5]! && addHomArgs[1]! == mapArgs[6]! do
      throwError "Original AddHom field changed its exact source or target"
    let .ctorInfo addCtor ← Lean.getConstInfo ``AddHom.mk
      | throwError "Original AddHom constructor is not a stored constructor"
    let addTypeInfo ← Lean.getConstInfo ``AddHom
    unless addCtor.induct == ``AddHom && addCtor.numParams == 4 && addCtor.numFields == 2 &&
        addCtor.levelParams == addTypeInfo.levelParams do
      throwError "Original AddHom constructor layout changed"
    let addValue := Lean.mkAppN (Lean.mkConst addCtor.name addHomLevels)
      (addHomArgs ++ #[f, hAdd])
    let value := Lean.mkAppN (Lean.mkConst mapCtor.name mapLevels)
      (mapArgs ++ #[addValue, hSmul])
    if value.hasMVar || value.hasLevelMVar || value.hasLooseBVars then
      throwError "Original constructor term contains unresolved or loose variables"
    pure ()
    Lean.Elab.Tactic.closeMainGoal (Lean.Name.mkSimple "p043_original_linear_constructor") value
    pure ()
end

p043_local_caps_observe "linear_whole_public"
def linear : p043_local_caps_whole_type% (@p043CompactCapsWholeLinear.{u}) :=
  @p043CompactCapsWholeLinear.{u}

p043_local_caps_observe "linear_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CompactCapsWholeLinear
  let aliasInfo ← Lean.getConstInfo ``linear
  pure ()
  let aliasValue ← match aliasInfo with
    | .defnInfo info => pure info.value
    | _ => throwError "Original cap linear map must remain an ordinary definition"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Whole cap linear map changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Whole cap linear map value is not the unapplied private definition"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Whole cap linear map has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Whole cap linear map changed the original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Whole cap linear map changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``LinearMap && result.getAppArgs.size == 11 do
    throwError "Whole cap linear map changed its actual bundled linear-map result"
  let args := result.getAppArgs
  unless args[0]!.consumeMData.isConstOf ``Real && args[1]!.consumeMData.isConstOf ``Real &&
      args[4]!.consumeMData.getAppFn.isConstOf ``RingHom.id do
    throwError "Whole cap linear map changed its real identity scalar homomorphism"
  let domain := args[5]!.consumeMData
  let domainArgs := domain.getAppArgs
  unless domain.getAppFn.isConstOf ``CapPair && domainArgs.size == 11 do
    throwError "Whole cap linear map lost the actual original CapPair domain"
  let domainBVars : Array Nat := #[12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 0]
  for idx in [:domainBVars.size] do
    unless domainArgs[idx]!.consumeMData == Lean.Expr.bvar domainBVars[idx]! do
      throwError "Whole cap linear map changed an original CapPair domain argument"
  let target := args[6]!.consumeMData
  unless target.getAppFn.isConstOf ``Subtype && target.getAppArgs.size == 2 do
    throwError "Whole cap linear map lost the original selected-Core subtype carrier"
  let targetArgs := target.getAppArgs
  let .lam _ carrier predicateBody binderInfo := targetArgs[1]!.consumeMData
    | throwError "Whole cap linear map lost the exact selected-Core membership predicate"
  unless binderInfo == Lean.BinderInfo.default && carrier == targetArgs[0]! do
    throwError "Whole cap linear map changed its target predicate binder carrier"
  let membership := predicateBody.consumeMData
  unless membership.getAppFn.isConstOf ``Membership.mem && membership.getAppArgs.size == 5 do
    throwError "Whole cap linear map changed the original target membership application"
  let membershipArgs := membership.getAppArgs
  unless membershipArgs[0]! == carrier.liftLooseBVars 0 1 &&
      membershipArgs[4]!.consumeMData == Lean.Expr.bvar 0 do
    throwError "Whole cap linear map changed the membership carrier or bound element"
  let submoduleType := membershipArgs[1]!.consumeMData
  let submoduleArgs := submoduleType.getAppArgs
  unless submoduleType.getAppFn.isConstOf ``Submodule && submoduleArgs.size == 5 &&
      submoduleArgs[0]!.consumeMData.isConstOf ``Real &&
      submoduleArgs[1]! == membershipArgs[0]! do
    throwError "Whole cap linear map changed the original real target submodule type"
  let memberInstance := membershipArgs[2]!.consumeMData
  let memberInstanceArgs := memberInstance.getAppArgs
  unless memberInstance.getAppFn.isConstOf ``SetLike.instMembership && memberInstanceArgs.size == 3 &&
      memberInstanceArgs[0]! == membershipArgs[1]! &&
      memberInstanceArgs[1]! == membershipArgs[0]! do
    throwError "Whole cap linear map changed the original target SetLike membership"
  let setLikeInstance := memberInstanceArgs[2]!.consumeMData
  unless setLikeInstance.getAppFn.isConstOf ``Submodule.setLike &&
      setLikeInstance.getAppArgs == submoduleArgs do
    throwError "Whole cap linear map changed the original submodule membership dictionary"
  let selectedCore := membershipArgs[3]!.consumeMData
  unless selectedCore.getAppFn.isConstOf ``P043RotationSelectedCore.Core &&
      selectedCore.getAppArgs.size == 11 do
    throwError "Whole cap linear map lost the actual original selected-Core predicate"
  let targetPrefixBVars : Array Nat := #[13, 12, 11, 9, 8, 7, 6, 5]
  for idx in [:targetPrefixBVars.size] do
    unless selectedCore.getAppArgs[idx]!.consumeMData == Lean.Expr.bvar targetPrefixBVars[idx]! do
      throwError "Whole cap linear map changed the original target geometry beneath the predicate binder"
  pure ()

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

#print axioms p043CompactCapsWholeLinear
#print axioms linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps

end
end SourceAssemblyPart7

end P043SourceLocalInverseAssemblyPart1
