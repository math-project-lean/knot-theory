import P043CoreCapCylinderRefinementOrdered
import P043RotationOutgoingCapSource
import P043OutgoingPhysicalChannel
import P043RotationOutgoingPhysicalSourceBase
import P043RotationIncomingCapSource
import P043RotationCapSources
import P043RotationCanonicalGlue
import P043RotationSelectedCore

set_option maxErrors 1 -- P043_FIRST_ERROR_REPORTING_ONLY

/-! Same original paired-field representation; exact checked guard body, unique local support names. -/
namespace P043CapsBetaProjectionSupport
open Lean Meta Elab Term

private def projectionPhase (label : String) : TermElabM Unit := do
  pure ()

private def guardedProjection (structureName projectionName : Name) (index : Nat)
    (value : Expr) : TermElabM Expr := do
  projectionPhase "PROJECTION:GUARD_ENTER"
  let value ← instantiateMVars value
  let valueType ← instantiateMVars (← whnf (← inferType value))
  projectionPhase "PROJECTION:WITNESS_TYPE_RESOLVED"
  let witnessFlags := Json.mkObj [
    ("value_has_mvars", toJson value.hasMVar),
    ("value_type_has_mvars", toJson valueType.hasMVar)]
  pure ()
  unless !value.hasMVar && !valueType.hasMVar do
    throwError "Original projection witness unresolved: value={value.hasMVar}, type={valueType.hasMVar}"
  let .const actualStructure levels := valueType.getAppFn
    | throwError "Original witness type has no constant structure head"
  unless actualStructure == structureName && valueType.getAppNumArgs == 8 do
    throwError "Original witness is not the exact eight-parameter PairedShape"
  let env ← getEnv
  let some info := env.getProjectionFnInfo? projectionName
    | throwError "Missing original projection metadata: {projectionName}"
  unless info.ctorName == structureName ++ `mk && info.numParams == 8 &&
      info.i == index && !info.fromClass do
    throwError "Unexpected original projection metadata: {projectionName}"
  let .ctorInfo ctor ← getConstInfo info.ctorName
    | throwError "Original projection constructor is not a constructor"
  unless ctor.induct == structureName && ctor.cidx == 0 &&
      ctor.numParams == 8 && ctor.numFields == 8 do
    throwError "Unexpected original PairedShape constructor metadata"
  let structureInfo ← getConstInfo structureName
  let projectionInfo ← getConstInfo projectionName
  unless projectionInfo.levelParams == structureInfo.levelParams &&
      levels.length == structureInfo.levelParams.length do
    throwError "Original projection universe parameter order does not match its structure"
  projectionPhase "PROJECTION:METADATA_CHECKED"
  let ordinaryField := mkAppN (mkConst projectionName levels) (valueType.getAppArgs.push value)
  unless !ordinaryField.hasMVar do
    throwError "Reconstructed original field retains unresolved metavariables"
  let projected := Expr.proj structureName index value
  projectionPhase "PROJECTION:BEFORE_PRIMITIVE_TYPE_INFERENCE"
  let projectedType ← instantiateMVars (← inferType projected)
  projectionPhase "PROJECTION:PRIMITIVE_TYPE_INFERRED"
  let ordinaryType ← instantiateMVars (← inferType ordinaryField)
  unless !projectedType.hasMVar && !ordinaryType.hasMVar do
    throwError "Original projection inferred types retain unresolved metavariables"
  projectionPhase "PROJECTION:ORDINARY_TYPE_INFERRED"
  unless ← isDefEq projectedType ordinaryType do
    throwError "Primitive original projection has a different type"
  projectionPhase "PROJECTION:TYPES_DEFEQ"
  unless ← isDefEq projected ordinaryField do
    throwError "Primitive original projection differs from the ordinary original field"
  projectionPhase "PROJECTION:VALUES_DEFEQ"
  let record := Json.mkObj [
    ("kind", toJson "GUARDED_PRIMITIVE_PROJECTION_OF_SAME_ORIGINAL_WITNESS"),
    ("structure", toJson structureName.toString),
    ("projection", toJson projectionName.toString),
    ("field_index", toJson index),
    ("constructor", toJson ctor.name.toString),
    ("parameter_count", toJson ctor.numParams),
    ("field_count", toJson ctor.numFields),
    ("universe_parameters", toJson (structureInfo.levelParams.map Name.toString)),
    ("original_getter_universe_order_matches_structure", toJson true),
    ("ordinary_getter_uses_exact_witness_type_parameters_and_same_witness", toJson true),
    ("witness_is_free_variable", toJson value.isFVar),
    ("witness_field_and_inferred_types_have_no_metavariables", toJson true),
    ("inferred_type_definitionally_equal", toJson true),
    ("ordinary_original_field_definitionally_equal", toJson true),
    ("ordinary_kernel_check_still_required", toJson true)]
  pure ()
  logInfo record.compress
  return projected

elab "p043_caps_beta_B% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
    1 value

elab "p043_caps_beta_Q% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.Q
    0 value

end P043CapsBetaProjectionSupport


/-! The two same-w beta transports from SourceCaps; original public names and theorem groups are retained. -/
section SourceAssemblyPart2
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open P037OriginalSourceSections P037PairedNative P037SameWitness

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance]
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSources.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043RotationCapSources
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor (p043_caps_beta_B% w)
local notation "betaEq" => (p043_caps_beta_Q% w).betaEq.trans (w.beta_eq.trans (p043_caps_beta_B% w).same_beta.symm)

theorem cutoff_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (g∘(normalized809Family x d n S hn (p043_caps_beta_Q% w).D7.charts.beta i).projection)
      (normalized809Family x d n S hn (p043_caps_beta_Q% w).D7.charts.beta i).domain := by
  have hB := P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor (p043_caps_beta_B% w) i
  exact (congrArg (fun β : ℝ =>
    ContDiffOn ℝ ∞ (g∘(normalized809Family x d n S hn β i).projection)
      (normalized809Family x d n S hn β i).domain) betaEq).mpr hB

theorem support_source (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn (p043_caps_beta_Q% w).D7.charts.beta i).domain)
    (hp : (normalized809Family x d n S hn (p043_caps_beta_Q% w).D7.charts.beta i).projection z∈tsupport g) :
    z∈sourceDomain (hn:=hn) (β:=(p043_caps_beta_Q% w).D7.charts.beta) (P043RotationCapSources.index x d n S) i := by
  have hB := P043RotationCapSources.support_sourceDomain x d n S hn anchor (p043_caps_beta_B% w) i z
  exact ((congrArg (fun β : ℝ =>
    z∈(normalized809Family x d n S hn β i).domain →
    (normalized809Family x d n S hn β i).projection z∈tsupport g →
    z∈P037OriginalSourceSections.sourceDomain (hn:=hn) (β:=β)
      (P043RotationCapSources.index x d n S) i) betaEq).mpr hB) hz hp

/- Independent complete original APIs, using ordinary w.Q and w.B spellings. These are validation obligations. -/
#check (@cutoff_smooth.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0<n)
    (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (i : Normalized809Index x d n S),
    ContDiffOn ℝ ∞ ((P043RotationPhysicalCutoff.gC x d n S hn anchor w.B)∘(normalized809Family x d n S hn w.Q.D7.charts.beta i).projection)
      (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain )
#check (@support_source.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0<n)
    (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hp : (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z∈tsupport (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B)),
    z∈sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) (P043RotationCapSources.index x d n S) i )

#print axioms cutoff_smooth
#print axioms support_source
-- No private/generated/kind filtering: audit every local stored declaration.
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let infos ← env.getLocalConstantInfos (skipTheoremSubDecls := false)
  unless !infos.isEmpty do throwError "No local declarations found for complete axiom audit"
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut badNames : Array Lean.Name := #[]
  for ci in infos do
    let axs ← Lean.collectAxioms ci.name
    let bad := axs.filter (fun a => !allowed.contains a)
    let record := Lean.Json.mkObj [
      ("declaration", Lean.toJson ci.name.toString),
      ("axioms", Lean.toJson (axs.toList.map Lean.Name.toString)),
      ("forbidden", Lean.toJson (bad.toList.map Lean.Name.toString))]
    IO.println ("P043_ALL_LOCAL_AXIOMS " ++ record.compress)
    if !bad.isEmpty then badNames := badNames.push ci.name
  IO.println ("P043_ALL_LOCAL_COUNT " ++ toString infos.size)
  unless badNames.isEmpty do
    throwError "Forbidden recursive axioms in local declarations: {badNames}"
  IO.println "P043_ALL_LOCAL_AXIOMS_OK"
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps

end
end SourceAssemblyPart2
