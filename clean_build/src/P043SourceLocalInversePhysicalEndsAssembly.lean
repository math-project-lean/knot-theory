import P043InverseOutgoingPhysicalColumn
import P043CanonicalOutgoingColumnRead

section P043SourceLocalInverseAssemblyPart2
/-! Original helper P043OriginalIncomingPhysicalInverse; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! The actual incoming A-to-cylinder source column on the literal N01
physical quotient channel, with the unchanged signed original core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalInverse
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open P043RotationNativeCoordinates P043OriginalIncomingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "channel" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)


-- Report actual stored parent binders/lets/universes before the new ordinary proof.
p043_incoming_canonical_observe "physical_ends_005_parent_api_evidence"
run_cmd do
  let suppliers : Array Lean.Name := #[``sourceLinear_physical,
    ``P043OriginalIncomingInverseTensor.tensor_read, ``congrFun, ``DFunLike.congr_fun, ``Eq.trans]
  let mut evidence : Array Lean.Json := #[]
  for supplier in suppliers do
    let info ← Lean.getConstInfo supplier
    let mut rest := info.type
    let mut binders : Array Lean.Json := #[]
    for _ in [:64] do
      match rest.consumeMData with
      | .forallE name type body binderInfo =>
        binders := binders.push (Lean.Json.mkObj [
          ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr binderInfo)),
          ("domain_hash_not_identity_proof", Lean.toJson (toString type.hash))])
        rest := body
      | _ => break
    let mut lets : Array Lean.Json := #[]
    for _ in [:8] do
      match rest.consumeMData with
      | .letE name type value body nondep =>
        lets := lets.push (Lean.Json.mkObj [
          ("name", Lean.toJson name.toString), ("nondependent", Lean.toJson nondep),
          ("type_hash_not_identity_proof", Lean.toJson (toString type.hash)),
          ("value_hash_not_identity_proof", Lean.toJson (toString value.hash))])
        rest := body.instantiate1 value
      | _ => break
    evidence := evidence.push (Lean.Json.mkObj [
      ("name", Lean.toJson info.name.toString),
      ("level_params", Lean.toJson (info.levelParams.map Lean.Name.toString)),
      ("forall_binders", Lean.Json.arr binders), ("post_forall_lets", Lean.Json.arr lets),
      ("type_hash_not_identity_proof", Lean.toJson (toString info.type.hash))])
  pure ()

section
p043_incoming_canonical_observe "physical_ends_005_whole_private"
private def p043IncomingPhysicalDeepWhole (delta mu : ℝ) (s : (channel delta mu).SourceCore)
    (p : deep) (v : Fin 1→Model 4) :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let hPhysical := sourceLinear_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s
  let hPosting := congrFun hPhysical (posting n x d S p)
  let hVector := DFunLike.congr_fun hPosting v
  let hTensor := P043OriginalIncomingInverseTensor.tensor_read x d n S hS hAb anchor hR tau hn w.B pos D26
    (liftCore x d n S hS hAb anchor hn w D26 delta mu s)
    (liftCore_signed x d n S hS hAb anchor hn w D26 delta mu s) p v
  hVector.trans hTensor
end

p043_incoming_canonical_observe "physical_ends_005"
theorem sourceLinear_deep :
    p043_inverse_whole_constant_type% (@p043IncomingPhysicalDeepWhole.{u}) :=
  @p043IncomingPhysicalDeepWhole.{u}

p043_incoming_canonical_observe "physical_ends_005_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043IncomingPhysicalDeepWhole
  let publicInfo ← Lean.getConstInfo ``sourceLinear_deep
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original incoming physical deep readback must remain a theorem"
  unless privateInfo.levelParams.length == 1 &&
      publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Incoming deep readback changed the complete private type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Incoming deep readback is not the exact unapplied ordinary supplier proof"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "pos", "anchor", "hR", "tau", "hn", "w", "D26", "R1", "delta", "mu", "s", "p", "v"]
  let mut rest := publicInfo.type
  let mut actualBinders : Array Lean.Json := #[]
  for index in [:expectedNames.size] do
    let .forallE name type body binderInfo := rest.consumeMData
      | throwError "Incoming deep readback lost an original parameter"
    if index == 3 then
      unless binderInfo == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Incoming deep readback changed the original NeZero n"
    else
      unless name == Lean.Name.mkSimple expectedNames[index]! && binderInfo == Lean.BinderInfo.default do
        throwError "Incoming deep readback changed original binder name, order or kind"
    actualBinders := actualBinders.push (Lean.Json.mkObj [
      ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr binderInfo)),
      ("domain_hash_not_identity_proof", Lean.toJson (toString type.hash))])
    rest := body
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
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Incoming deep readback lost its original equality or added public arguments"
  pure ()

p043_incoming_canonical_observe "physical_ends_005_original_full_type_readback"
#check (@sourceLinear_deep.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
      (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
      (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
      (D26 : GG26Data x d S hS hAb anchor)
      (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) 1)
      (delta mu : ℝ)
      (s : (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore)
      (p : deep) (v : Fin 1→Model 4),
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      physicalTensor S R1 (sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s)
        (posting n x d S p) v=
        P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B p.val •
          actualOriginalFrame S.bundle (posting n x d S p)
            (colour n x d S hS hAb anchor hR tau p
              (tangent x d S hS hAb anchor J C cv
                (liftCore x d n S hS hAb anchor hn w D26 delta mu s) p.val
                (fun a=>(derivative n x d S hS hn p).symm (v a)))))
#print axioms p043IncomingPhysicalDeepWhole

p043_incoming_canonical_observe "physical_ends_006_whole_private"
private def p043IncomingPhysicalOutsideWhole (delta mu : ℝ) (s : (channel delta mu).SourceCore)
    (q : Complement S.completion) (hq : q∉range (posting n x d S)) :=
  let hPhysical := sourceLinear_physical x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s
  let hPoint := congrFun hPhysical q
  let hTensor := P043OriginalIncomingInverseTensor.tensor_outside x d n S hS hAb anchor hR tau hn w.B
    (liftCore x d n S hS hAb anchor hn w D26 delta mu s) q hq
  hPoint.trans hTensor

p043_incoming_canonical_observe "physical_ends_006"
theorem sourceLinear_outside :
    p043_inverse_whole_constant_type% (@p043IncomingPhysicalOutsideWhole.{u}) :=
  @p043IncomingPhysicalOutsideWhole.{u}

p043_incoming_canonical_observe "physical_ends_006_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043IncomingPhysicalOutsideWhole
  let publicInfo ← Lean.getConstInfo ``sourceLinear_outside
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original incoming physical outside readback must remain a theorem"
  unless privateInfo.levelParams.length == 1 &&
      publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Incoming outside readback changed the complete private type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Incoming outside readback is not the exact unapplied ordinary supplier proof"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "pos", "anchor", "hR", "tau", "hn", "w", "D26", "R1", "delta", "mu", "s", "q", "hq"]
  let mut rest := publicInfo.type
  let mut actualBinders : Array Lean.Json := #[]
  for index in [:expectedNames.size] do
    let .forallE name type body binderInfo := rest.consumeMData
      | throwError "Incoming outside readback lost an original parameter"
    if index == 3 then
      unless binderInfo == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Incoming outside readback changed the original NeZero n"
    else
      unless name == Lean.Name.mkSimple expectedNames[index]! && binderInfo == Lean.BinderInfo.default do
        throwError "Incoming outside readback changed original binder name, order or kind"
    actualBinders := actualBinders.push (Lean.Json.mkObj [
      ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr binderInfo)),
      ("domain_hash_not_identity_proof", Lean.toJson (toString type.hash))])
    rest := body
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
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Incoming outside readback lost its original equality or added public arguments"
  pure ()

p043_incoming_canonical_observe "physical_ends_006_original_full_type_readback"
private theorem p043IncomingOutsideOriginalFullLiteral :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
      (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
      (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
      (D26 : GG26Data x d S hS hAb anchor)
      (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) 1)
      (delta mu : ℝ)
      (s : (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore)
      (q : Complement S.completion) (hq : q∉range (posting n x d S)),
      physicalTensor S R1 (sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s) q=0 :=
  @sourceLinear_outside.{u}
#print axioms p043IncomingPhysicalOutsideWhole

#print axioms sourceLinear
#print axioms sourceLinear_physical
#print axioms sourceLinear_deep
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalInverse

end
end SourceAssemblyPart1

end P043SourceLocalInverseAssemblyPart2

