import P043OriginalIncomingProjectedScalar

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- Diagnostic first-error reporting; all proof/kernel/resource options stay unchanged.


/-! Preserved helper: P043GlobalIncomingTargetReadback. -/
section P043GlobalOriginalForwardEnergyAssemblyPart2


/-! The incoming original two-form term has exactly both physical slots.
The native alternating projection is read back as the literal physical
two-form wherever the original end is regular, and as zero below cutoff. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingTargetReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative
open P043RotationNativeCoordinates P039FlatSignedSource P043RotationPhysicalCutoff
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderCore
open P043OriginalIncomingCylinderHodge
open P043OriginalIncomingCylinderTarget P043NativeLocalTensorDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "A" => ofDiffeomorphicCover J C cv
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Rout" => nativeOrdered x d S hS hAb anchor A 2
local notation "Raout" => nativeAlternating x d S hS hAb anchor A 2
local notation "AC" => ActualNativeCores.TwoForm A V B Raout
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance forwardTargetReadNormed : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance forwardTargetReadInner : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalIncomingPhysicalForward.targetLinear
  x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 delta mu
local notation "old" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
variable (s : Analytic.A07.targetCore S hS R0 Ra)


p043_original_cylinder_observe "cylinder_002a_original_forward_prefix_private"
private def p043IncomingWholeForwardProof (delta mu : ℝ)
    (s : Analytic.A07.targetCore S hS R0 Ra) :=
    let hValue := P043OriginalIncomingPhysicalForward.targetLinear_value
      x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 delta mu s
    let hDescend := P043CoreCapCylinderRefinementTargetMonoid.descendLinear_apply x d S hS hAb anchor D26 J C cv F
      (P043PhysicalCylinderProjection.Incoming.action_zero n)
      (P043PhysicalCylinderProjection.Incoming.action_add n)
      (P043PhysicalCylinderProjection.Incoming.orbit_type n)
      (P043IncomingCylinderAtlas.coverData n x d w.B.gamma
        (@GG41OriginalSelection.gamma_pos x d n S hn anchor w.B)
        (P043IncomingCylinderChannel.weight._proof_2 x d n hn S anchor w.B))
      (P037ProductOriented.incomingCylinderMetric x d n hn S hS)
      (P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor w.B) (fun _ _=>rfl)
      (P043OriginalIncomingCylinderTarget.targetLinear x d n S hS hAb anchor hR tau hn w Ra R2 R0)
      (P043OriginalIncomingCylinderTarget.target_scalar_signed x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26)
      (P043OriginalIncomingCylinderTarget.target_two_signed x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26) s
    hValue.trans hDescend

p043_original_cylinder_observe "cylinder_002a_original_forward_prefix_saved_full20_guard"
run_cmd do
  let info ← Lean.getConstInfo ``p043IncomingWholeForwardProof
  let definition ← match info with
    | .defnInfo value => pure value
    | _ => throwError "Original cylinder forward prefix must be an ordinary private definition"
  let closed := !info.type.hasMVar && !info.type.hasLevelMVar &&
    !info.type.hasFVar && !info.type.hasLooseBVars &&
    !definition.value.hasMVar && !definition.value.hasLevelMVar &&
    !definition.value.hasFVar && !definition.value.hasLooseBVars
  let refs := definition.value.getUsedConstants
  unless closed && !refs.contains ``sorryAx &&
      info.levelParams == [Lean.Name.mkSimple "u"] do
    throwError "Original cylinder forward prefix has unresolved variables, recovery sorry or changed universes"
  unless refs.contains ``P043OriginalIncomingPhysicalForward.targetLinear_value &&
      refs.contains ``P043CoreCapCylinderRefinementTargetMonoid.descendLinear_apply &&
      refs.contains ``Eq.trans do
    throwError "Original cylinder forward prefix lost an original supplier or the original equality transitivity"
  let expectedNames : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "pos", "anchor", "hR", "tau", "hn", "w", "Ra", "R2", "R0", "D26", "delta", "mu", "s"]
  let mut rest := info.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Original cylinder forward prefix has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Original cylinder forward prefix changed the NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Original cylinder forward prefix changed original binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Original cylinder forward prefix is not the original equality after all original binders"
  pure ()


theorem incoming_forward_target_read : p043_cylinder_whole_type% (@p043IncomingWholeForwardProof.{u}) :=
  @p043IncomingWholeForwardProof.{u}
#print axioms incoming_forward_target_read

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingTargetReadback


end
end P043GlobalOriginalForwardEnergyAssemblyPart2

