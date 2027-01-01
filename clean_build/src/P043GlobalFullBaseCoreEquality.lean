import P043GlobalChannelEnergyAssembly

set_option maxErrors 1 -- original first-actual-error policy

/-! Preserved helper: P043GlobalSelectedSourceEnergy. -/
section P043GlobalChannelEnergyAssemblyPart4


/-! Reconstructing the unchanged selected source on its full normalized
family and selecting it back preserves every actual core field. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedSourceEnergy
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
variable (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)

local notation "family" => fullData x d n S hn anchor w hS hAb pos hR s

section

p043_channel_observe "cp492_full_base_actual_ext_suppliers"
run_cmd do
  let mut rows : Array Lean.Json := #[]
  for name in #[``NativeCompactCore.ext_on, ``ContinuousMultilinearMap.ext] do
    let info ← Lean.getConstInfo name
    let mut rest := info.type
    let mut binders : Array Lean.Json := #[]
    for index in [:64] do
      match rest.consumeMData with
      | .forallE binder type body bi =>
        binders := binders.push (Lean.Json.mkObj [
          ("index", Lean.toJson index), ("name", Lean.toJson binder.toString),
          ("binder_info", Lean.toJson (reprStr bi)),
          ("type_hash_not_identity_proof", Lean.toJson (toString type.hash))])
        rest := body
      | _ => break
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson info.name.toString),
      ("own_universe_parameters", Lean.toJson (info.levelParams.map Lean.Name.toString)),
      ("foralls", Lean.Json.arr binders),
      ("stored_type_hash_not_identity_proof", Lean.toJson (toString info.type.hash))])
  pure ()

p043_channel_observe "cp492_full_base_inferred_private"
private def p043GlobalFullBaseCoreWholeProof
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
      (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) :=
  NativeCompactCore.ext_on
    (s := P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1
      (fullData x d n S hn anchor w hS hAb pos hR s).value (fullData x d n S hn anchor w hS hAb pos hR s).smooth (fun A z hz v=>(fullData x d n S hn anchor w hS hAb pos hR s).covariant A z hz v))
    (t := s)
    (fun i z hz =>
      ContinuousMultilinearMap.ext (fun v =>
        (selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i).injective <|
          let hValue := P043GlobalAddedChartEnergy.baseCore_value
            x d n S hn anchor w hS hAb pos hR
            1 (fullData x d n S hn anchor w hS hAb pos hR s).value (fullData x d n S hn anchor w hS hAb pos hR s).smooth
            (fun A z hz v => (fullData x d n S hn anchor w hS hAb pos hR s).covariant A z hz v) i z
          let hProjected := congrArg
            (fun T : NativeOrdered 4 1 (selectedFibre x d n S hS hAb anchor hn w.Q.D7 i) =>
              selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (T v)) hValue
          hProjected.trans
            ((P043RotationSelectedTensorCore.family_read x d n S hS hAb anchor hn w.Q.D7
              1 (fullData x d n S hn anchor w hS hAb pos hR s).value i z hz v).trans
              (full_source_readback x d n S hn anchor w hS hAb pos hR s i z hz v).symm)))

p043_channel_observe "cp492_full_base_private_original13_guard"
run_cmd do
  let info ← Lean.getConstInfo ``p043GlobalFullBaseCoreWholeProof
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
  for _ in [:8] do
    match rest.consumeMData with
    | .letE name type value body nondep =>
      actualLets := actualLets.push (Lean.Json.mkObj [
        ("name", Lean.toJson name.toString), ("nondependent", Lean.toJson nondep),
        ("type_hash_not_identity_proof", Lean.toJson (toString type.hash)),
        ("value_hash_not_identity_proof", Lean.toJson (toString value.hash))])
      rest := body.instantiate1 value
    | _ => break
  pure ()
  let .defnInfo proofInfo := info
    | throwError "Inferred base-core equality supplier is not its ordinary private definition"
  unless info.levelParams.length == 1 && !info.type.hasMVar && !info.type.hasLevelMVar &&
      !info.type.hasFVar && !info.type.hasLooseBVars &&
      !proofInfo.value.hasMVar && !proofInfo.value.hasLevelMVar &&
      !proofInfo.value.hasFVar && !proofInfo.value.hasLooseBVars do
    throwError "Inferred base-core equality changed its closed proof/type/universe layout"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hn", "", "anchor", "w", "hS", "hAb", "pos", "hR", "s"]
  rest := info.type
  for index in [:expectedNames.size] do
    let .forallE name type body bi := rest.consumeMData
      | throwError "Inferred base-core equality lost an original outer argument"
    if index == 5 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 2 do
        throwError "Inferred base-core equality changed original NeZero n at outer index5"
    else
      unless name == Lean.Name.mkSimple expectedNames[index]! && bi == Lean.BinderInfo.default do
        throwError "Inferred base-core equality changed an original outer binder name/order/kind"
    rest := body
  for _ in [:8] do
    match rest.consumeMData with
    | .letE _ _ value body _ => rest := body.instantiate1 value
    | _ => break
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Inferred base-core equality lost its exact equality result or added outer arguments"

p043_channel_observe "cp458_full_baseCore_eq"
theorem full_baseCore_eq :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
      (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29),
      P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1
        (fullData x d n S hn anchor w hS hAb pos hR s).value
        (fullData x d n S hn anchor w hS hAb pos hR s).smooth
        (fun A z hz v => (fullData x d n S hn anchor w hS hAb pos hR s).covariant A z hz v) = s :=
  @p043GlobalFullBaseCoreWholeProof.{u}


end

#print axioms p043GlobalFullBaseCoreWholeProof
#print axioms full_baseCore_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedSourceEnergy

end
end P043GlobalChannelEnergyAssemblyPart4

