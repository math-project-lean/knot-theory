import P043OutgoingOriginalBoundaryMeasure
import P043IncomingOriginalBoundaryMeasure


/-! Compact projections of the exact original paired witness for FullCollar.
The comparison getter uses the resolved witness type's same universes, eight
parameters and self. Metadata, inferred types, definitional equality and the
ordinary kernel checker validate the returned primitive projection. -/
namespace P043FullCollarProjectionSupport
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

elab "p043_full_collar_B% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
    1 value

elab "p043_full_collar_Q% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.Q
    0 value

end P043FullCollarProjectionSupport


/-! The already identified boundary factors promote the preserved small
seam to every literal slice inside the SAME accepted gamma. This uses the
actual full-gamma product measure and leaves Q, B, and all measures fixed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalFullCollarMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingPhysicalMeasure001 SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open P043CollarMeasurePullbackTools
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

include hS in
theorem outgoing_cap_pullback_of_B
    (B : GG41OriginalSelection x d n S hn anchor) (epsilon : ℝ) (he : epsilon≤B.gamma) :
    Measure.comap (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans B.gamma_lt_width.le))
      (actualOutgoingMeasureOnX x d S.completion B.nu)=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) := by
  have h1 := P043OutgoingOriginalBoundaryMeasure.cap_pullback x d n S epsilon
    (he.trans B.gamma_lt_width.le) B.nu
  have h2 := P043OutgoingCollarSliceMeasure.slice_pullback x d n S hn anchor B hS epsilon he
  have h3 := congrArg (fun nu : Measure UnitS3 => nu.prod (outgoingAcceptedRawTimeMeasure epsilon))
    (P043OutgoingOriginalBoundaryMeasure.boundary_eq x d n S hS hn anchor B)
  exact h1.trans (h2.trans (h3.trans
    (P043OriginalCollarSliceMeasure.physical_pullback S hS anchor true epsilon).symm))

include hS in
theorem incoming_cap_pullback_of_B
    (B : GG41OriginalSelection x d n S hn anchor) (epsilon : ℝ) (he : epsilon≤B.gamma) :
    Measure.comap (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans B.gamma_lt_width.le))
      (actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn))=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) := by
  have h1 := P043IncomingOriginalBoundaryMeasure.cap_pullback x d n S epsilon
    (he.trans B.gamma_lt_width.le) (incomingActualPhysicalMeasure x d S hn)
  have h2 := P043IncomingCollarSliceMeasure.slice_pullback x d n S hS hn epsilon
    (he.trans B.gamma_lt_width.le) (he.trans B.gamma_le_incoming)
  have h3 := congrArg (fun nu : Measure UnitS3 => nu.prod (outgoingAcceptedRawTimeMeasure epsilon))
    (P043IncomingOriginalBoundaryMeasure.boundary_eq x d n S hS hn anchor B)
  exact h1.trans (h2.trans (h3.trans
    (P043OriginalCollarSliceMeasure.physical_pullback S hS anchor false epsilon).symm))

include hS in
theorem outgoing_cap_pullback (epsilon : ℝ) (he : epsilon≤(p043_full_collar_B% w).gamma) :
    Measure.comap (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))
      (actualOutgoingMeasureOnX x d S.completion (p043_full_collar_B% w).nu)=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) :=
  outgoing_cap_pullback_of_B x d n S hS hn anchor (p043_full_collar_B% w) epsilon he

include hS in
theorem incoming_cap_pullback (epsilon : ℝ) (he : epsilon≤(p043_full_collar_B% w).gamma) :
    Measure.comap (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))
      (actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn))=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) :=
  incoming_cap_pullback_of_B x d n S hS hn anchor (p043_full_collar_B% w) epsilon he

include hS in
theorem outgoing_pullback (epsilon : ℝ) (he : epsilon≤(p043_full_collar_B% w).gamma) :
    Measure.comap (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)) (p043_full_collar_Q% w).mu=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) :=
  (comap_restrict_of_range
    (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))
    (P043OutgoingSameBSeamGeometry.compactPoint_isOpenEmbedding x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)).measurableEmbedding
    (p043_full_collar_Q% w).mu (actualMeasureOutgoing x d S.completion)
    (P043OutgoingSameBSeamGeometry.compact_range_outgoing x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))).symm.trans
    ((congrArg (Measure.comap
      (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
        (he.trans (p043_full_collar_B% w).gamma_lt_width.le)))
      (P043CompactPhysicalMeasureReadback.outgoing x d n S hn anchor w)).trans
      (outgoing_cap_pullback x d n S hS hn anchor w epsilon he))

include hS in
theorem incoming_pullback (epsilon : ℝ) (he : epsilon≤(p043_full_collar_B% w).gamma) :
    Measure.comap (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)) (p043_full_collar_Q% w).mu=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) :=
  (comap_restrict_of_range
    (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))
    (P043IncomingSameBSeamGeometry.compactPoint_isOpenEmbedding x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)).measurableEmbedding
    (p043_full_collar_Q% w).mu (actualMeasureIncoming x d S.completion)
    (P043IncomingSameBSeamGeometry.compact_range_incoming x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))).symm.trans
    ((congrArg (Measure.comap
      (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
        (he.trans (p043_full_collar_B% w).gamma_lt_width.le)))
      (P043CompactPhysicalMeasureReadback.incoming x d n S hn anchor w)).trans
      (incoming_cap_pullback x d n S hS hn anchor w epsilon he))

include hS in
theorem outgoing_pushforward (epsilon : ℝ) (he : epsilon≤(p043_full_collar_B% w).gamma) :
    Measure.map (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))
      (Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
        (KnotHolonomy.P002I02.originalFullMeasure S))=
    (p043_full_collar_Q% w).mu.restrict (range (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))) :=
  (congrArg (Measure.map
    (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)))
    (outgoing_pullback x d n S hS hn anchor w epsilon he).symm).trans
    ((P043OutgoingSameBSeamGeometry.compactPoint_isOpenEmbedding x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)).measurableEmbedding.map_comap (p043_full_collar_Q% w).mu)

include hS in
theorem incoming_pushforward (epsilon : ℝ) (he : epsilon≤(p043_full_collar_B% w).gamma) :
    Measure.map (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))
      (Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
        (KnotHolonomy.P002I02.originalFullMeasure S))=
    (p043_full_collar_Q% w).mu.restrict (range (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le))) :=
  (congrArg (Measure.map
    (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)))
    (incoming_pullback x d n S hS hn anchor w epsilon he).symm).trans
    ((P043IncomingSameBSeamGeometry.compactPoint_isOpenEmbedding x d n S epsilon
      (he.trans (p043_full_collar_B% w).gamma_lt_width.le)).measurableEmbedding.map_comap (p043_full_collar_Q% w).mu)


/- The following ascriptions preserve every original public binder and result. -/
#check (@outgoing_cap_pullback.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (epsilon : ℝ) (he : epsilon≤w.B.gamma),
    Measure.comap (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le))
      (actualOutgoingMeasureOnX x d S.completion w.B.nu)=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) )
#check (@incoming_cap_pullback.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (epsilon : ℝ) (he : epsilon≤w.B.gamma),
    Measure.comap (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le))
      (actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn))=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) )
#check (@outgoing_pullback.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (epsilon : ℝ) (he : epsilon≤w.B.gamma),
    Measure.comap (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le)) w.Q.mu=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) )
#check (@incoming_pullback.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (epsilon : ℝ) (he : epsilon≤w.B.gamma),
    Measure.comap (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le)) w.Q.mu=
    Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
      (KnotHolonomy.P002I02.originalFullMeasure S) )
#check (@outgoing_pushforward.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (epsilon : ℝ) (he : epsilon≤w.B.gamma),
    Measure.map (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le))
      (Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S true epsilon)
        (KnotHolonomy.P002I02.originalFullMeasure S))=
    w.Q.mu.restrict (range (P043OutgoingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le))) )
#check (@incoming_pushforward.{u} :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor),
  ∀ (epsilon : ℝ) (he : epsilon≤w.B.gamma),
    Measure.map (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le))
      (Measure.comap (P043OriginalCollarSliceGeometry.physicalPoint S false epsilon)
        (KnotHolonomy.P002I02.originalFullMeasure S))=
    w.Q.mu.restrict (range (P043IncomingSameBSeamGeometry.compactPoint x d n S epsilon
      (he.trans w.B.gamma_lt_width.le))) )


#print axioms outgoing_cap_pullback_of_B
#print axioms incoming_cap_pullback_of_B
#print axioms outgoing_cap_pullback
#print axioms incoming_cap_pullback
#print axioms outgoing_pullback
#print axioms incoming_pullback
#print axioms outgoing_pushforward
#print axioms incoming_pushforward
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
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalFullCollarMeasure
