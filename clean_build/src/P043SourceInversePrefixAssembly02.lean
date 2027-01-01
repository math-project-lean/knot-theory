import P043SourceInversePrefixAssembly01
import P043RotationCompactOriginalLinearitySupport

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- P043_FIRST_ERROR_REPORTING_ONLY

namespace P043InverseDiagnosticObserver
open Lean Elab Command
syntax (name := p043InverseObserve) "p043_inverse_observe " str command : command
@[command_elab p043InverseObserve]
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
end P043InverseDiagnosticObserver

namespace P043InversePublicTypeProfile
open Lean Meta Elab Term

private partial def stripMetadata (e : Expr) : Expr :=
  match e with
  | .mdata _ value => stripMetadata value
  | _ => e

private partial def firstDifference (left right : Expr) (path : String) :
    Option (String × Expr × Expr) := Id.run do
  let left := stripMetadata left
  let right := stripMetadata right
  if left == right then return none
  match left, right with
  | .app lf la, .app rf ra =>
    match firstDifference lf rf (path ++ ".function") with
    | some difference => return some difference
    | none => return firstDifference la ra (path ++ ".argument")
  | .lam _ lt lb li, .lam _ rt rb ri =>
    if li != ri then return some (path ++ ".binderInfo", left, right)
    match firstDifference lt rt (path ++ ".binderType") with
    | some difference => return some difference
    | none => return firstDifference lb rb (path ++ ".body")
  | .forallE _ lt lb li, .forallE _ rt rb ri =>
    if li != ri then return some (path ++ ".binderInfo", left, right)
    match firstDifference lt rt (path ++ ".binderType") with
    | some difference => return some difference
    | none => return firstDifference lb rb (path ++ ".body")
  | .letE _ lt lv lb ln, .letE _ rt rv rb rn =>
    if ln != rn then return some (path ++ ".letInfo", left, right)
    match firstDifference lt rt (path ++ ".letType") with
    | some difference => return some difference
    | none =>
      match firstDifference lv rv (path ++ ".letValue") with
      | some difference => return some difference
      | none => return firstDifference lb rb (path ++ ".letBody")
  | .proj ln li le, .proj rn ri re =>
    if ln != rn || li != ri then return some (path ++ ".projection", left, right)
    return firstDifference le re (path ++ ".projectedValue")
  | _, _ => return some (path, left, right)

private def writePhase (label : String) : TermElabM Unit := do
  pure ()

private def brief (e : Expr) : Json :=
  let e := e.consumeMData
  let head := match e.getAppFn with
    | .const n levels => "const:" ++ n.toString ++ " levels=" ++ toString levels
    | .fvar id => "fvar:" ++ id.name.toString
    | .bvar i => "bvar:" ++ toString i
    | .sort level => "sort:" ++ toString level
    | .lam .. => "lambda"
    | .forallE .. => "forall"
    | .letE .. => "let"
    | .mvar .. => "mvar"
    | .lit .. => "literal"
    | .proj n i _ => "projection:" ++ n.toString ++ "." ++ toString i
    | _ => "other"
  Json.mkObj [("head", toJson head), ("app_args", toJson e.getAppNumArgs),
    ("approx_depth", toJson (toString e.approxDepth)), ("hash", toJson (toString e.hash)),
    ("has_mvars", toJson e.hasMVar)]

syntax (name := p043InversePublicTypeArgument)
  "p043_inverse_profile_argument% " ident term:max : term

@[term_elab p043InversePublicTypeArgument]
def elabArgument : TermElab := fun stx expectedType? => do
  let label := stx[1].getId.toString
  let phase := "INVERSE_PUBLIC_ARGUMENT:" ++ label ++ ":"
  writePhase (phase ++ "ELAB_BEGIN")
  let result ← elabTerm stx[2] none
  writePhase (phase ++ "ELAB_RETURNED")
  synthesizeSyntheticMVarsNoPostponing
  writePhase (phase ++ "SYNTHESIS_RETURNED")
  let result ← instantiateMVars result
  let actualType ← instantiateMVars (← inferType result)
  writePhase (phase ++ "TYPE_INFERRED")
  let expectedType? ← match expectedType? with
    | none => pure none
    | some expected => pure (some (← instantiateMVars expected))
  writePhase (phase ++ "RAW_COMPARISON_BEGIN")
  let expectedRecord := match expectedType? with
    | none => Json.null
    | some expected =>
      let difference := firstDifference expected actualType "argument_type"
      let mismatch := match difference with
        | none => Json.null
        | some (path, left, right) => Json.mkObj [
            ("path", toJson path), ("expected_subexpression", brief left),
            ("actual_subexpression", brief right)]
      Json.mkObj [("expected", brief expected),
        ("raw_expr_equal", toJson (expected == actualType)),
        ("first_difference_ignoring_metadata_and_binder_names", mismatch)]
  writePhase (phase ++ "RAW_COMPARISON_RETURNED")
  let record := Json.mkObj [
    ("kind", toJson "EXACT_ORIGINAL_ARGUMENT_RAW_TYPE_OBSERVATION_ONLY"),
    ("argument", toJson label), ("term", brief result),
    ("actual_type", brief actualType), ("caller_expected_type", expectedRecord),
    ("independently_elaborated_without_expected_type", toJson true),
    ("explicit_isDefEq_or_type_assignment_performed", toJson false),
    ("same_argument_returned_unmodified", toJson true),
    ("ordinary_expected_type_conversion_and_kernel_still_required", toJson true)]
  pure ()
  writePhase (phase ++ "RETURN_BEFORE_EXPECTED_TYPE_CONVERSION")
  return result

-- Header elaboration returns only the already stored, fully instantiated type.
-- Normal theorem elaboration and the strict kernel still check the declaration.
open Lean Meta Elab Term in
elab "p043_inverse_whole_constant_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const _ _ := value.consumeMData
    | throwError "Whole type header requires an unapplied constant"
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar then
    throwError "Unresolved metavariables in whole type header"
  return type
end P043InversePublicTypeProfile

/-! Original helper P043OriginalCanonicalPhysicalRead; exact post-import bytes follow. -/
section SourceAssemblyPart12

/-! The actual canonical original SOURCE field, read in any normalized
regular chart through an actual arrow into an ordinary retained chart.
The original core supplies the field; the full coefficient family and
the true manifold derivative supply its physical reading. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCanonicalPhysicalRead
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapDivisor001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG06.Rescue809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections P026FullBundle P026FullFamilyGroupoid
open P026Ordinary P026FullOriginalRead
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043RotationOriginalSource
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R1)
local notation "source" => P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s
variable {i : Normalized809Index x d n S}
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (A : Arrow x d n S hn w.Q.D7.charts.beta i (.inr (.inr (.inr ⟨q,a⟩))))
  (z : E4) (hz : z∈A.base.source)

/-! CP350 unadopted trial: the exact proof is inferred in a private constant;
the unchanged public theorem below still checks its original expected type. -/
include hz in
private def p043CanonicalOneOrdinaryArrowProof (v : E4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let j : AllRetainedIndex x d n S := ⟨.inr (.inr (.inr ⟨q,a⟩)),⟨.inr ⟨q,a⟩,rfl⟩⟩
  have hFixed := congrArg (fun L : E4→L[ℝ]AdjointModel => L v)
    (canonicalOne_eqOn_fixed (β:=(p043_linear_original_Q% w).D7.charts.beta) source j A hz)
  have hSection := P043RotationOriginalSource.sourceSection_one
    x d n S hn anchor w hS hAb pos hR R1 s j (A.base z) (fderiv ℝ A.base z v)
  have hj : P043RotationOriginalSource.noncapIndex x d n S j=.inr ⟨q,a⟩ :=
    P043RotationOriginalSource.noncapIndex_mk x d n S (.inr ⟨q,a⟩)
  have hIndex := congrArg
    (fun k => P043RotationNoncap.ordered x d n S R1 s k (A.base z)
      (fun _ => fderiv ℝ A.base z v)) hj
  have hOrdered := P043RotationOrdinary.ordered_slots
    x d n S R1 s q a (A.base z) (fun _ : Fin 1 => fderiv ℝ A.base z v)
  have hRead := congrArg (fun value : AdjointModel => ((QF).E A z).symm value)
    (hSection.trans (hIndex.trans hOrdered))
  exact hFixed.trans hRead


-- CP355: the original private proof supplies the entire telescope and proposition.
-- No `include hz in` applies here; no section arguments are partially applied.
theorem canonical_one_ordinary_arrow :
    p043_inverse_whole_constant_type% (@p043CanonicalOneOrdinaryArrowProof.{u}) :=
  @p043CanonicalOneOrdinaryArrowProof.{u}


-- Guard the complete stored theorem, including universes and all binder metadata.
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CanonicalOneOrdinaryArrowProof
  let aliasInfo ← Lean.getConstInfo ``canonical_one_ordinary_arrow
  let aliasValue ← match aliasInfo with
    | .thmInfo thm => pure thm.value
    | _ => throwError "Original public arrow must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type do
    throwError "Whole arrow alias changed the complete private proof type"
  unless aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Whole arrow alias changed universe parameters"
  let expectedValue := Lean.Expr.const privateInfo.name (privateInfo.levelParams.map Lean.Level.param)
  unless aliasValue.consumeMData == expectedValue do
    throwError "Whole arrow alias value is not the unapplied original proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope aliasInfo.type
  unless binders.size == 20 do
    throwError "Original arrow proof expected 20 arguments, observed {binders.size}"
  unless binders == telescope privateInfo.type do
    throwError "Whole arrow alias changed binder order, type or implicit information"
  let rows := binders.toList.map fun (name, info, typeHash) => Lean.Json.mkObj [
    ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr info)),
    ("binder_type_hash", Lean.toJson (toString typeHash))]
  let record := Lean.Json.mkObj [
    ("kind", Lean.toJson "WHOLE_ORIGINAL_PRIVATE_PROOF_CONSTANT_ALIAS_GUARD"),
    ("ordinary_theorem_kind", Lean.toJson true),
    ("value_is_exact_private_constant", Lean.toJson true),
    ("full_type_raw_equal", Lean.toJson true),
    ("universe_params_equal", Lean.toJson true),
    ("binder_count", Lean.toJson binders.size),
    ("binders", Lean.toJson rows),
    ("private_constant", Lean.toJson privateInfo.name.toString),
    ("full_type_hash", Lean.toJson (toString aliasInfo.type.hash)),
    ("literal_original_expected_type_readback_still_required", Lean.toJson true),
    ("whole_module_strict_gate_and_final_audit_still_required", Lean.toJson true)]
  pure ()


/-! Supplemental expected-type readback against the literal original proposition.
This elaboration check is not a replacement for strict consumers or final kernel audit. -/
#check (canonical_one_ordinary_arrow x d n S hS hAb anchor hn w pos hR R1 s q a A z hz :
  ∀ (v : E4),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    canonicalOne source i z v=
      ((QF).E A z).symm
        ((actualOriginalFrame S.bundle (ordinaryPoint x d S q a (A.base z))).symm
          (physicalTensor S R1 s (ordinaryPoint x d S q a (A.base z))
            (fun _=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (A.base z)
              (fderiv ℝ A.base z v)))))

include hz in
p043_inverse_observe "arrow_original_lift_private"
private def p043ArrowOriginalLiftProof := by
  have hp := ordinary_lift x d n S (p043_linear_original_Q% w).D7.charts.beta q a (A.base z)
    (A.target (A.base.map_source hz))
  have hproj := A.projection z hz
  exact Eq.mp (congrArg
    (fun y => OriginalLift x d n S y (ordinaryPoint x d S q a (A.base z))) hproj) hp

p043_inverse_observe "arrow_original_lift"
theorem arrow_original_lift :
    p043_inverse_whole_constant_type% (@p043ArrowOriginalLiftProof.{u}) :=
  @p043ArrowOriginalLiftProof.{u}

p043_inverse_observe "arrow_original_lift_whole_type_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043ArrowOriginalLiftProof
  let aliasInfo ← Lean.getConstInfo ``arrow_original_lift
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original arrow lift must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Original arrow lift changed the complete proof type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Original arrow lift is not the unapplied original proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "anchor", "hn", "w", "i", "q", "a", "A", "z", "hz"]
  let mut rest := aliasInfo.type
  let mut binders : Array Lean.Json := #[]
  for index in [:expectedNames.size] do
    let .forallE name type body info := rest.consumeMData
      | throwError "Original arrow lift has missing original arguments"
    let expectedKind := if index == 7 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless name == Lean.Name.mkSimple expectedNames[index]! && info == expectedKind do
      throwError "Original arrow lift changed original argument name/order/kind at {index}: {name}"
    binders := binders.push (Lean.Json.mkObj [("name", Lean.toJson name.toString),
      ("binder_kind", Lean.toJson (reprStr info)), ("type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData.headBeta.consumeMData
  unless result.getAppFn.isConstOf ``OriginalLift && result.getAppArgs.size == 6 do
    throwError "Original arrow lift lost its original lift proposition"
  pure ()

p043_inverse_observe "arrow_original_lift_literal_original_type"
#check (arrow_original_lift x d n S anchor hn w q a A z hz : OriginalLift x d n S
    ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
    (ordinaryPoint x d S q a (A.base z)))

-- Keep the original lift-to-divisor argument generic before instantiating
-- the normalized chart and ordinary point of the concrete original arrow.
p043_inverse_observe "original_lift_nondivisor"
private theorem p043OriginalLiftNondivisor
    (y : ActualTwoCapAttachment x d S.completion) (p : Complement S.completion)
    (hlift : OriginalLift x d n S y p) :
    y ∉ actualTwoCapDivisor x d S.completion := by
  obtain ⟨r,hr,hproj⟩ := hlift
  intro hy
  rw [←hproj] at hy
  have hs := (actualTwoCapDivisor_original_readback x d S.completion r).mp hy
  exact p.property (hr ▸ hs)

include q a A hz in
p043_inverse_observe "arrow_regular"
theorem arrow_regular : P026FullRegularity.Regular x d n S hn w.Q.D7.charts.beta i z := by
  have hLift := arrow_original_lift x d n S anchor hn w q a A z hz
  change (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z∉
    actualTwoCapDivisor x d S.completion
  exact p043OriginalLiftNondivisor x d n S _ _ hLift

include hz in
p043_inverse_observe "canonical_one_physical_private"
private def p043CanonicalOnePhysicalProof (v : E4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hc := originalCoefficientFamily_physical x d n S hn anchor w hS hAb pos hR
    A z hz (arrow_regular x d n S anchor hn w q a A z hz)
    (ordinaryPoint x d S q a (A.base z))
    (arrow_original_lift x d n S anchor hn w q a A z hz) (canonicalOne source i z v)
  have hOrdinary := canonical_one_ordinary_arrow x d n S hS hAb anchor hn w pos hR R1 s q a A z hz v
  have hUnframed := (LinearIsometryEquiv.eq_symm_apply ((QF).E A z)).mp hOrdinary
  have hPhysical := (LinearIsometryEquiv.eq_symm_apply
    (actualOriginalFrame S.bundle (ordinaryPoint x d S q a (A.base z)))).mp hUnframed
  have hModel := @P026GG29Physical.originalModelRead_ordinary x d n S hn hS hAb anchor hR
    q a (A.base z) (ordinaryPoint x d S q a (A.base z))
      (((QF).E A z) (canonicalOne source i z v))
  have hModelPhysical := hModel.trans hPhysical
  have hFinal := hc.symm.trans hModelPhysical
  exact hFinal

p043_inverse_observe "canonical_one_physical"
theorem canonical_one_physical :
    p043_inverse_whole_constant_type% (@p043CanonicalOnePhysicalProof.{u}) :=
  @p043CanonicalOnePhysicalProof.{u}

p043_inverse_observe "canonical_one_physical_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CanonicalOnePhysicalProof
  let publicInfo ← Lean.getConstInfo ``canonical_one_physical
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original physical read must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Physical read alias changed the complete original proof type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Physical read alias is not the unapplied original proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope publicInfo.type
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR",
      "R1", "s", "i", "q", "a", "A", "z", "hz", "v"]
  unless binders.size == expectedNames.size && binders == telescope privateInfo.type do
    throwError "Physical read changed its complete original21-argument telescope"
  for index in [:expectedNames.size] do
    let (name, info, _) := binders[index]!
    let expectedInfo := if index == 3 then Lean.BinderInfo.instImplicit
      else if index == 14 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless info == expectedInfo do
      throwError "Physical read changed original argument explicitness"
    if index != 3 then
      unless name == Lean.Name.mkSimple expectedNames[index]! do
        throwError "Physical read changed original argument name or order"
  pure ()

p043_inverse_observe "canonical_one_physical_literal_original_type"
#check (canonical_one_physical x d n S hS hAb anchor hn w pos hR R1 s q a A z hz :
  ∀ (v : E4),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR i z
      (ordinaryPoint x d S q a (A.base z)) (canonicalOne source i z v)=
      physicalTensor S R1 s (ordinaryPoint x d S q a (A.base z))
        (fun _=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (A.base z)
          (fderiv ℝ A.base z v)))


-- The fixed Euclidean model identifies its tangent spaces definitionally.
-- Keep that conversion independent of the large original bundle data.
private theorem p043E4MFDerivEqualsFDeriv (f : E4 → E4) (z : E4) :
    mfderiv (𝓡 4) (𝓡 4) f z = fderiv ℝ f z :=
  mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := z)

include hz in
p043_inverse_observe "point_comp_derivative_private"
private def p043PointCompDerivativeProof := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hP : MDifferentiableAt (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (A.base z) :=
    (P043RotationOrdinaryParameter.parameter x d n S q a).mdifferentiableAt
    (by simp) (P043RotationOrdinaryParameter.parameter_source x d n S q a
      w.Q.D7.charts.beta (A.base z) (A.target (A.base.map_source hz)))
  have hA : MDifferentiableAt (𝓡 4) (𝓡 4) A.base z :=
    (A.smooth.contDiffAt (A.base.open_source.mem_nhds hz)).contMDiffAt.mdifferentiableAt (by simp)
  have hComp := mfderiv_comp z hP hA
  have hBase := p043E4MFDerivEqualsFDeriv (A.base : E4 → E4) z
  have hRead := congrArg
    (fun L : E4 →L[ℝ] E4 =>
      (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (A.base z)).comp L) hBase
  exact hComp.trans hRead

p043_inverse_observe "point_comp_derivative"
theorem point_comp_derivative :
    p043_inverse_whole_constant_type% (@p043PointCompDerivativeProof.{u}) :=
  @p043PointCompDerivativeProof.{u}

p043_inverse_observe "point_comp_derivative_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043PointCompDerivativeProof
  let publicInfo ← Lean.getConstInfo ``point_comp_derivative
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original derivative read must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Derivative read alias changed the complete original proof type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Derivative read alias is not the unapplied original proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope publicInfo.type
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "anchor", "hn", "w", "i", "q", "a", "A", "z", "hz"]
  unless binders.size == expectedNames.size && binders == telescope privateInfo.type do
    throwError "Derivative read changed its complete original13-argument telescope"
  for index in [:expectedNames.size] do
    let (name, info, _) := binders[index]!
    let expectedInfo := if index == 7 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless info == expectedInfo && name == Lean.Name.mkSimple expectedNames[index]! do
      throwError "Derivative read changed original argument name, order or explicitness"
  pure ()

p043_inverse_observe "point_comp_derivative_literal_original_type"
#check (point_comp_derivative x d n S anchor hn w q a A z hz :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    mfderiv (𝓡 4) (𝓡 4) ((ordinaryPoint x d S q a) ∘ A.base) z=
      (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (A.base z)).comp
        (fderiv ℝ A.base z))


include hz in
p043_inverse_observe "canonical_one_physical_comp_private"
private def p043CanonicalOnePhysicalCompProof (v : E4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hComp := point_comp_derivative x d n S anchor hn w q a A z hz
  have hRead := congrArg
    (fun L : E4 →L[ℝ] E4 =>
      physicalTensor S R1 s (ordinaryPoint x d S q a (A.base z)) (fun _ => L v)) hComp
  have hPhysical := canonical_one_physical x d n S hS hAb anchor hn w pos hR R1 s q a A z hz v
  exact hPhysical.trans hRead.symm

p043_inverse_observe "canonical_one_physical_comp"
theorem canonical_one_physical_comp :
    p043_inverse_whole_constant_type% (@p043CanonicalOnePhysicalCompProof.{u}) :=
  @p043CanonicalOnePhysicalCompProof.{u}

p043_inverse_observe "canonical_one_physical_comp_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CanonicalOnePhysicalCompProof
  let publicInfo ← Lean.getConstInfo ``canonical_one_physical_comp
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original physical composition read must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Physical composition alias changed the complete original proof type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Physical composition alias is not the unapplied original proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope publicInfo.type
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR",
      "R1", "s", "i", "q", "a", "A", "z", "hz", "v"]
  unless binders.size == expectedNames.size && binders == telescope privateInfo.type do
    throwError "Physical composition read changed its complete original21-argument telescope"
  for index in [:expectedNames.size] do
    let (name, info, _) := binders[index]!
    let expectedInfo := if index == 3 then Lean.BinderInfo.instImplicit
      else if index == 14 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless info == expectedInfo do
      throwError "Physical composition read changed original argument explicitness"
    if index != 3 then
      unless name == Lean.Name.mkSimple expectedNames[index]! do
        throwError "Physical composition read changed original argument name or order"
  pure ()

p043_inverse_observe "canonical_one_physical_comp_literal_original_type"
#check (canonical_one_physical_comp x d n S hS hAb anchor hn w pos hR R1 s q a A z hz :
  ∀ (v : E4),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR i z
      (ordinaryPoint x d S q a (A.base z)) (canonicalOne source i z v)=
      physicalTensor S R1 s (ordinaryPoint x d S q a (A.base z))
        (fun _=>mfderiv (𝓡 4) (𝓡 4) ((ordinaryPoint x d S q a) ∘ A.base) z v))


#print axioms canonical_one_physical_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCanonicalPhysicalRead

end
end SourceAssemblyPart12
