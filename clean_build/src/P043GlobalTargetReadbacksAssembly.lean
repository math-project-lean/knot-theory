import P053N12OriginalActualChannels
import P043GlobalOutgoingEnergy
import P043CoreCapCylinderPhysicalTarget
import P043GlobalCapCylinderNativeBound
import P043CapOutgoingFieldRead
import P043SourceCapsAssembly
import P043GlobalIncomingEnergy
import P043OriginalOutgoingPhysicalForward
import P043OriginalIncomingPhysicalTarget
import P043GlobalPhysicalReadbacksAssembly
import P043N04OriginalTargetLinearityPrefixAssembly
import P043N04CapTargetAssembly
import P043GlobalChannelEnergyFinalAssembly
import P043N04OriginalTargetFieldProofAssembly

/-! Preserved helper: P043RotationSelectedTargetOrderedReadback. -/
section P043GlobalTargetReadbacksAssemblyPart1

/-! Actual same-Q selected scalar and genuine self-dual two-form cores.
The alternating projection is the identity on every source two-form; the
metric and Hodge are the original N11 compact channel's literal fields. -/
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
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

variable (s : SourceSection x d n S hn w.Q.D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
  (h0 : ∀i,ContDiffOn ℝ ∞ (s.scalar i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (h2 : ∀i,ContDiffOn ℝ ∞ (s.two i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)


p043_channel_observe "cp502_global_alternating_actual_supplier_layouts"
run_cmd do
  for declName in #[``NativeCompactCore.ext_on, ``NativeTargetJets.alternatingCoreToOrdered,
      ``alternating, ``orderedTwo] do
    let info ← Lean.getConstInfo declName
    let mut rest := info.type
    let mut binders : Array Lean.Json := #[]
    let mut kinds : Array Lean.BinderInfo := #[]
    let mut names : Array String := #[]
    for index in [:64] do
      match rest.consumeMData with
      | .forallE name type body bi =>
        binders := binders.push (Lean.Json.mkObj [
          ("index", Lean.toJson index), ("name", Lean.toJson name.toString),
          ("binder_info", Lean.toJson (reprStr bi)),
          ("type_hash_not_identity_proof", Lean.toJson (toString type.hash))])
        kinds := kinds.push bi
        names := names.push name.toString
        rest := body
      | _ => break
    let mut lets : Array Lean.Json := #[]
    let mut afterLets := rest
    for _ in [:16] do
      match afterLets.consumeMData with
      | .letE name type value body nondep =>
        lets := lets.push (Lean.Json.mkObj [
          ("name", Lean.toJson name.toString), ("nondependent", Lean.toJson nondep),
          ("type_hash_not_identity_proof", Lean.toJson (toString type.hash)),
          ("value_hash_not_identity_proof", Lean.toJson (toString value.hash))])
        afterLets := body.instantiate1 value
      | _ => break
    let supplierLabel := if declName == ``NativeCompactCore.ext_on then "ext_on"
      else if declName == ``NativeTargetJets.alternatingCoreToOrdered then "alternating_to_ordered"
      else if declName == ``alternating then "alternating" else "orderedTwo"
    pure ()
    unless lets.isEmpty && !info.type.hasMVar && !info.type.hasLevelMVar &&
        !info.type.hasFVar && !info.type.hasLooseBVars do
      throwError "Original alternating supplier changed its closed type or acquired a trailing let"
    if declName == ``NativeCompactCore.ext_on then
      unless kinds == #[.implicit, .instImplicit, .implicit, .implicit,
          .instImplicit, .instImplicit, .implicit, .implicit, .implicit, .default] &&
          names[7]! == "s" && names[8]! == "t" && names[9]! == "h" &&
          info.levelParams.map Lean.Name.toString == ["u", "v"] do
        throwError "Original ext_on actual ten-forall/named-endpoint/universe API changed"
      unless rest.consumeMData.getAppFn.isConstOf ``Eq &&
          rest.consumeMData.getAppArgs.size == 3 do
        throwError "Original ext_on no longer has its equality result"
    else if declName == ``NativeTargetJets.alternatingCoreToOrdered then
      unless kinds == #[.implicit, .instImplicit, .implicit, .implicit,
          .instImplicit, .instImplicit, .implicit, .implicit, .default, .default] &&
          names[8]! == "Ra" && names[9]! == "Ro" &&
          info.levelParams.map Lean.Name.toString == ["u", "v"] do
        throwError "Original alternating-to-ordered actual ten-forall/universe API changed"
      unless rest.consumeMData.getAppFn.isConstOf ``LinearMap &&
          rest.consumeMData.getAppArgs.size == 11 do
        throwError "Original alternating-to-ordered result is no longer its stored linear map"
    else
      unless names == #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "s", "h2"] &&
          kinds.size == 13 && kinds.all (fun bi => bi == .default) &&
          info.levelParams.map Lean.Name.toString == ["u"] do
        throwError "Original selected endpoint changed its thirteen explicit arguments or universe"

p043_channel_observe "cp502_global_alternating_whole_private"
private def p043GlobalAlternatingInclusionWholeProof :=
  show (_ : Prop) from by
    refine NativeCompactCore.ext_on
      (s := NativeTargetJets.alternatingCoreToOrdered
        ((P).D29.tensor.alternating 2) ((P).D29.tensor.ordered 2)
        (alternating x d n S hS hAb anchor hn w pos hR s h2))
      (t := orderedTwo x d n S hS hAb anchor hn w pos hR s h2) ?_
    intro i z hz
    apply ContinuousMultilinearMap.ext
    intro v
    change (alternating x d n S hS hAb anchor hn w pos hR s h2).val i z v=
      (orderedTwo x d n S hS hAb anchor hn w pos hR s h2).val i z v
    have hRead := two_read x d n S hS hAb anchor hn w pos hR s h2 i z hz
    have hSlot := congrArg (fun T : NativeAlternating 4 2 (F i) => T v) hRead
    refine hSlot.trans ?_
    apply (e i).injective
    change e i ((e i).symm (s.two (w.Q.D7.charts.finite.index i) z v))=
      e i ((orderedTwo x d n S hS hAb anchor hn w pos hR s h2).val i z v)
    have hEval := (e i).apply_symm_apply (s.two (w.Q.D7.charts.finite.index i) z v)
    refine hEval.trans ?_
    exact (P043RotationSelectedOrdered.core_read x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
      (P043RotationFullOrderedSection.two s h2) univ isCompact_univ
      (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z hz v).symm


p043_channel_observe "cp502_global_alternating_private_full13_guard"
run_cmd do
  let info ← Lean.getConstInfo ``p043GlobalAlternatingInclusionWholeProof
  let mut rest := info.type
  let mut actualBinders : Array Lean.Json := #[]
  for index in [:64] do
    match rest.consumeMData with
    | .forallE name type body bi =>
      actualBinders := actualBinders.push (Lean.Json.mkObj [
        ("index", Lean.toJson index), ("name", Lean.toJson name.toString),
        ("binder_info", Lean.toJson (reprStr bi)),
        ("type_hash_not_identity_proof", Lean.toJson (toString type.hash))])
      rest := body
    | _ => break
  let mut actualLets : Array Lean.Json := #[]
  let mut afterLets := rest
  for _ in [:16] do
    match afterLets.consumeMData with
    | .letE name type value body nondep =>
      actualLets := actualLets.push (Lean.Json.mkObj [
        ("name", Lean.toJson name.toString), ("nondependent", Lean.toJson nondep),
        ("type_hash_not_identity_proof", Lean.toJson (toString type.hash)),
        ("value_hash_not_identity_proof", Lean.toJson (toString value.hash))])
      afterLets := body.instantiate1 value
    | _ => break
  pure ()
  let .defnInfo proofInfo := info
    | throwError "Original alternating private declaration has an unexpected constant kind"
  unless info.levelParams.map Lean.Name.toString == ["u"] && actualLets.isEmpty &&
      !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar && !info.type.hasLooseBVars &&
      !proofInfo.value.hasMVar && !proofInfo.value.hasLevelMVar &&
      !proofInfo.value.hasFVar && !proofInfo.value.hasLooseBVars do
    throwError "Original alternating private proof/type/universe/let layout changed"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "s", "h2"]
  rest := info.type
  for index in [:expectedNames.size] do
    let .forallE name _ body bi := rest.consumeMData
      | throwError "Original alternating private declaration lost an original full13 argument"
    unless name == Lean.Name.mkSimple expectedNames[index]! && bi == Lean.BinderInfo.default do
      throwError "Original alternating private full13 name/order/binder kind changed"
    rest := body
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Original alternating private declaration added an argument/let or lost equality"

p043_channel_observe "global_target_001_alternating_inclusion"
theorem alternating_inclusion :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
      (S : ASDSetup.Raw.{u} d.disk n x.omega)
      (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
      (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
      (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
      (s : SourceSection x d n S hn w.Q.D7.charts.beta
        (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
        (Normalized809Index x d n S) id)
      (h2 : ∀i,ContDiffOn ℝ ∞ (s.two i)
        (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain),
    NativeTargetJets.alternatingCoreToOrdered ((P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.tensor.alternating 2) ((P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.tensor.ordered 2)
      (alternating x d n S hS hAb anchor hn w pos hR s h2)=
        orderedTwo x d n S hS hAb anchor hn w pos hR s h2 :=
  @p043GlobalAlternatingInclusionWholeProof.{u}

p043_channel_observe "cp502_global_alternating_public_full13_guard"
run_cmd do
  let info ← Lean.getConstInfo ``alternating_inclusion
  let mut rest := info.type
  let mut actualBinders : Array Lean.Json := #[]
  for index in [:64] do
    match rest.consumeMData with
    | .forallE name type body bi =>
      actualBinders := actualBinders.push (Lean.Json.mkObj [
        ("index", Lean.toJson index), ("name", Lean.toJson name.toString),
        ("binder_info", Lean.toJson (reprStr bi)),
        ("type_hash_not_identity_proof", Lean.toJson (toString type.hash))])
      rest := body
    | _ => break
  let mut actualLets : Array Lean.Json := #[]
  let mut afterLets := rest
  for _ in [:16] do
    match afterLets.consumeMData with
    | .letE name type value body nondep =>
      actualLets := actualLets.push (Lean.Json.mkObj [
        ("name", Lean.toJson name.toString), ("nondependent", Lean.toJson nondep),
        ("type_hash_not_identity_proof", Lean.toJson (toString type.hash)),
        ("value_hash_not_identity_proof", Lean.toJson (toString value.hash))])
      afterLets := body.instantiate1 value
    | _ => break
  pure ()
  let .thmInfo proofInfo := info
    | throwError "Original alternating public declaration has an unexpected constant kind"
  unless info.levelParams.map Lean.Name.toString == ["u"] && actualLets.isEmpty &&
      !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar && !info.type.hasLooseBVars &&
      !proofInfo.value.hasMVar && !proofInfo.value.hasLevelMVar &&
      !proofInfo.value.hasFVar && !proofInfo.value.hasLooseBVars do
    throwError "Original alternating public proof/type/universe/let layout changed"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "s", "h2"]
  rest := info.type
  for index in [:expectedNames.size] do
    let .forallE name _ body bi := rest.consumeMData
      | throwError "Original alternating public declaration lost an original full13 argument"
    unless name == Lean.Name.mkSimple expectedNames[index]! && bi == Lean.BinderInfo.default do
      throwError "Original alternating public full13 name/order/binder kind changed"
    rest := body
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Original alternating public declaration added an argument/let or lost equality"
  let privateInfo ← Lean.getConstInfo ``p043GlobalAlternatingInclusionWholeProof
  let expectedValue := Lean.Expr.const privateInfo.name (info.levelParams.map Lean.Level.param)
  unless proofInfo.value == expectedValue do
    throwError "Original full13 public theorem is not the exact unapplied private constant"

p043_channel_observe "cp504_core_two_whole_private"
set_option profiler false in
set_option profiler.threshold 100 in
private def p043GlobalCoreTwoInclusionWhole
    (h0 : ∀i,ContDiffOn ℝ ∞ (s.scalar i)
      (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (h2 : ∀i,ContDiffOn ℝ ∞ (s.two i)
      (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hsd : ∀i z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain→
      calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
        (s.two i z)=s.two i z) :=
  show (_ : Prop) from by
    exact alternating_inclusion x d n S hS hAb anchor hn w pos hR s h2

p043_channel_observe "global_target_002_core_two_inclusion_public"
set_option profiler false in
set_option profiler.threshold 100 in
theorem core_two_inclusion :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
      (S : ASDSetup.Raw.{u} d.disk n x.omega)
      (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
      (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
      (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
      (s : SourceSection x d n S hn w.Q.D7.charts.beta
        (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
        (Normalized809Index x d n S) id)
      (h0 : ∀i,ContDiffOn ℝ ∞ (s.scalar i)
        (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
      (h2 : ∀i,ContDiffOn ℝ ∞ (s.two i)
        (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
      (hsd : ∀i z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain→
        calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
          (s.two i z)=s.two i z),
    NativeTargetJets.alternatingCoreToOrdered
      ((P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.tensor.alternating 2)
      ((P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.tensor.ordered 2)
      (core x d n S hS hAb anchor hn w pos hR s h0 h2 hsd).2.val=
        orderedTwo x d n S hS hAb anchor hn w pos hR s h2 :=
  @p043GlobalCoreTwoInclusionWhole.{u}


p043_channel_observe "cp504_core_two_full15_layout_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043GlobalCoreTwoInclusionWhole
  let publicInfo ← Lean.getConstInfo ``core_two_inclusion
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "s", "h0", "h2", "hsd"]
  for info in #[privateInfo,publicInfo] do
    unless info.levelParams.map Lean.Name.toString == ["u"] &&
        !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar && !info.type.hasLooseBVars do
      throwError "Original core-two full15 type/universe is not closed"
    let mut rest := info.type
    for name in expectedNames do
      let .forallE actualName _ body bi := rest.consumeMData
        | throwError "Original core-two full15 argument missing"
      unless actualName == Lean.Name.mkSimple name && bi == .default do
        throwError "Original core-two full15 order/name/binder kind changed"
      rest := body
    unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
      throwError "Original core-two full15 gained an argument/let or lost equality"
  let .defnInfo privateDef := privateInfo
    | throwError "Original core-two private proof has wrong constant kind"
  let .thmInfo publicTheorem := publicInfo
    | throwError "Original core-two public proof has wrong constant kind"
  unless !privateDef.value.hasMVar && !privateDef.value.hasLevelMVar &&
      !privateDef.value.hasFVar && !privateDef.value.hasLooseBVars &&
      publicTheorem.value == Lean.Expr.const privateInfo.name (publicInfo.levelParams.map Lean.Level.param) do
    throwError "Original core-two full15 public theorem is not its closed whole private proof"
  pure ()

/- The targeted inline axiom print for core_two_inclusion is deferred to the
mandatory final recursive audit of every stored type/value, including this
public theorem and its private helper. This marker is not an audit pass. -/
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget

end
end P043GlobalTargetReadbacksAssemblyPart1
