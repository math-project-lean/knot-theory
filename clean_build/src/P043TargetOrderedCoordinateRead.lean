import P043N04OriginalTargetPrefixAssembly
import P043RotationCompactOriginalLinearitySupport

set_option maxErrors 1

namespace P043OriginalTargetDiagnosticObserver
open Lean Elab Command
syntax (name := p043OriginalTargetObserve) "p043_original_target_observe " str command : command
@[command_elab p043OriginalTargetObserve]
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
end P043OriginalTargetDiagnosticObserver

namespace P043OriginalScalarWholeConstantType
open Lean Meta Elab Term in
elab "p043_original_scalar_whole_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const _ _ := value.consumeMData
    | throwError "Whole type header requires an unapplied constant"
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar then throwError "Unresolved whole-proof metavariables"
  return type
end P043OriginalScalarWholeConstantType

namespace P043OriginalTargetWholeGuardMemo
open Lean

private abbrev Cache := ExprStructMap Bool

/-- Preserve the exact structural constant predicate, visiting shared subtrees once. -/
private def mentionsAux (wanted : Name) (e : Expr) (cache : Cache) : Bool × Cache :=
  if let some hit := cache[ExprStructEq.mk e]? then
    (hit, cache)
  else
    let result : Bool × Cache :=
      match e with
      | .const name _ => (name == wanted, cache)
      | .app f a =>
        let (left, cache) := mentionsAux wanted f cache
        if left then (true, cache) else mentionsAux wanted a cache
      | .lam _ type body _ | .forallE _ type body _ =>
        let (left, cache) := mentionsAux wanted type cache
        if left then (true, cache) else mentionsAux wanted body cache
      | .letE _ type value body _ =>
        let (first, cache) := mentionsAux wanted type cache
        if first then (true, cache) else
          let (second, cache) := mentionsAux wanted value cache
          if second then (true, cache) else mentionsAux wanted body cache
      | .mdata _ body => mentionsAux wanted body cache
      | .proj _ _ body => mentionsAux wanted body cache
      | _ => (false, cache)
    (result.1, result.2.insert (ExprStructEq.mk e) result.1)
termination_by structural e

def mentions (wanted : Name) (e : Expr) : Bool :=
  (mentionsAux wanted e {}).1

end P043OriginalTargetWholeGuardMemo


/-! Preserved helper module: P043RotationSelectedTargetLinearity. -/
section P043N04OriginalTargetAssemblyPart5


/-! Pointwise linearity of the actual scalar and genuine SD2 compact target. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget.selectedTargetAttachmentTopology
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget.selectedTargetAttachmentCompactSpace
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn (p043_linear_original_Q% w) hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7

p043_original_target_observe "SmoothScalar"
def SmoothScalar (s : SourceSection x d n S hn (p043_linear_original_Q% w).D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id) : Prop := ∀i,ContDiffOn ℝ ∞ (s.scalar i)
  (normalized809Family x d n S hn (p043_linear_original_Q% w).D7.charts.beta i).domain

p043_original_target_observe "SmoothTwo"
def SmoothTwo (s : SourceSection x d n S hn (p043_linear_original_Q% w).D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id) : Prop := ∀i,ContDiffOn ℝ ∞ (s.two i)
  (normalized809Family x d n S hn (p043_linear_original_Q% w).D7.charts.beta i).domain

p043_original_target_observe "SelfDual"
def SelfDual (s : SourceSection x d n S hn (p043_linear_original_Q% w).D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id) : Prop := ∀i z,
  z∈(normalized809Family x d n S hn (p043_linear_original_Q% w).D7.charts.beta i).domain→
  calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1 (s.two i z)=s.two i z

variable (s t u : SourceSection x d n S hn (p043_linear_original_Q% w).D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
  (hs0 : SmoothScalar x d n S hS hAb anchor hn w pos hR s)
  (ht0 : SmoothScalar x d n S hS hAb anchor hn w pos hR t)
  (hu0 : SmoothScalar x d n S hS hAb anchor hn w pos hR u)
  (hs2 : SmoothTwo x d n S hS hAb anchor hn w pos hR s)
  (ht2 : SmoothTwo x d n S hS hAb anchor hn w pos hR t)
  (hu2 : SmoothTwo x d n S hS hAb anchor hn w pos hR u)
  (hsd : SelfDual x d n S hS hAb anchor hn w pos hR s)
  (htd : SelfDual x d n S hS hAb anchor hn w pos hR t)
  (hud : SelfDual x d n S hS hAb anchor hn w pos hR u)

p043_original_target_observe "core_scalar_read_inferred_private"
private def p043OriginalCoreScalarReadProof
    (i : (p043_linear_original_Q% w).D7.native.Chart) (z : E4)
    (hz : z∈(p043_linear_original_Q% w).D7.native.domain i) (v : Fin 0→E4) := by
  -- Keep the actual original core on the left of the inferred whole equation.
  have hstart := congrArg
    (fun C : P043RotationSelectedOrdered.Core x d n S hS hAb anchor hn
      (p043_linear_original_Q% w).D7 (P).D28 (P).D29 0 => e i (C.val i z v))
    (Eq.refl ((core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).1))
  have hread := P043RotationSelectedOrdered.core_read x d n S hS hAb anchor hn
    (p043_linear_original_Q% w).D7 (P).D28 (P).D29
    (P043RotationFullOrderedSection.scalar s hs0) univ isCompact_univ
    (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z hz v
  -- Fix the right endpoint to the original scalar, not a generic family value.
  have hfinish := Eq.refl (s.scalar ((p043_linear_original_Q% w).D7.charts.finite.index i) z)
  exact hstart.trans (hread.trans hfinish)

p043_original_target_observe "core_scalar_read"
theorem core_scalar_read :
    p043_original_scalar_whole_type% (@p043OriginalCoreScalarReadProof.{u}) :=
  @p043OriginalCoreScalarReadProof.{u}

p043_original_target_observe "core_scalar_whole_alias_guard"
run_cmd do
  let guardStarted ← IO.monoMsNow
  let privateInfo ← Lean.getConstInfo ``p043OriginalCoreScalarReadProof
  let aliasInfo ← Lean.getConstInfo ``core_scalar_read
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original scalar read must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Scalar read alias changed the whole inferred type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Scalar read alias is not the unapplied original whole-proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "s", "hs0", "hs2", "hsd", "i", "z", "hz", "v"]
  let mut rest := aliasInfo.type
  for name in expectedNames do
    let .forallE actual _ body bi := rest.consumeMData | throwError "Scalar read has missing original arguments"
    unless actual == Lean.Name.mkSimple name && bi == Lean.BinderInfo.default do
      throwError "Scalar read changed original argument name/order/kind"
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Scalar read result is not a full equality"
  let mentionsOriginalCore := P043OriginalTargetWholeGuardMemo.mentions ``core
  unless mentionsOriginalCore result.getAppArgs[1]! do
    throwError "Scalar read lost the actual original core on the left endpoint"
  pure ()

p043_original_target_observe "core_scalar_original_type_readback"
#check (fun (i : (p043_linear_original_Q% w).D7.native.Chart) (z : E4)
    (hz : z∈(p043_linear_original_Q% w).D7.native.domain i) (v : Fin 0→E4) =>
  (core_scalar_read x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd i z hz v :
    e i ((core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).1.val i z v)=
      s.scalar ((p043_linear_original_Q% w).D7.charts.finite.index i) z))

p043_original_target_observe "core_two_read_inferred_private"
private def p043OriginalCoreTwoReadProof
    (i : (p043_linear_original_Q% w).D7.native.Chart) (z : E4)
    (hz : z∈(p043_linear_original_Q% w).D7.native.domain i) := by
  have hstart := Eq.refl ((core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).2.val.val i z)
  have hread := two_read x d n S hS hAb anchor hn w pos hR s hs2 i z hz
  exact hstart.trans hread

p043_original_target_observe "core_two_read"
theorem core_two_read :
    p043_original_scalar_whole_type% (@p043OriginalCoreTwoReadProof.{u}) :=
  @p043OriginalCoreTwoReadProof.{u}

p043_original_target_observe "core_two_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCoreTwoReadProof
  let aliasInfo ← Lean.getConstInfo ``core_two_read
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original two read must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Two read alias changed the whole inferred type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Two read alias is not the unapplied original whole-proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "s", "hs0", "hs2", "hsd", "i", "z", "hz"]
  let mut rest := aliasInfo.type
  for name in expectedNames do
    let .forallE actual _ body bi := rest.consumeMData | throwError "Two read has missing original arguments"
    unless actual == Lean.Name.mkSimple name && bi == Lean.BinderInfo.default do
      throwError "Two read changed original argument name/order/kind"
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Two read result is not a full equality"
  unless P043OriginalTargetWholeGuardMemo.mentions ``core result.getAppArgs[1]! do
    throwError "Two read lost the actual original core on the left endpoint"
  pure ()

p043_original_target_observe "core_two_original_type_readback"
#check (fun (i : (p043_linear_original_Q% w).D7.native.Chart) (z : E4)
    (hz : z∈(p043_linear_original_Q% w).D7.native.domain i) =>
  (core_two_read x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd i z hz :
    (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).2.val.val i z=
      (e i).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        (s.two ((p043_linear_original_Q% w).D7.charts.finite.index i) z)))
#print axioms p043OriginalCoreTwoReadProof
#print axioms core_two_read

#print axioms p043OriginalCoreScalarReadProof
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget

end
end P043N04OriginalTargetAssemblyPart5
