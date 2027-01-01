import P043OutgoingPositiveMetricReadback

set_option linter.unusedSectionVars false
/-! Preserved helper module: P043RotationOutgoingPositiveSelfDual. -/
section P043N04CapTargetAssemblyPart7


/-! The true outgoing quotient target, lifted to the unchanged full
positive native cover. Restriction changes neither metric nor any slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPositiveSelfDual
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037Hodge P037BandFields
open P043RotationOutgoingPhysicalSource P043RotationOutgoingPhysicalTargetSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
local notation "Chan" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS

def old_project_apply (s : (Chan).TargetCore) (i) (z : NativeE 4)
    (hz : letI := CS; z∈(C i).target) (v : Fin 2→NativeE 4) :=
  letI := CS
  let T : NativeE 4 [⋀^Fin 2]→L[ℝ]V := {
    toContinuousMultilinearMap := (oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val i z
    map_eq_zero_of_eq' := fun a j k hajk hjk=>
      oldTwo_alternating x d n S hS hAb anchor hn w D26 delta mu s i z hz a j k hajk hjk }
  congrArg (fun U : NativeE 4 [⋀^Fin 2]→L[ℝ]V=>U v)
    (P043AlternatingTwoProjection.project_alternating T)

p043_cap_observe "old_project_read_private"
private def capProjectByRestriction (s : (Chan).TargetCore) (i) (z : NativeE 4)
    (hz : letI := CS; z∈(C i).target) :=
  letI := CS
  let p := P043RotationRestrictedCore.pointIndex (𝓡 4) C i z hz
  let hp : z∈(Cs p).target :=
    P043RotationRestrictedCore.pointIndex_target (𝓡 4) C G zeroLaw addLaw orbitLaw i z hz
  let he := P043RotationRestrictedCore.lift_read x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G D
      (orderedTwo x d n S hS hAb anchor hn w D26 delta mu s)).val p z hp
  let hproject := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => NativeE 4) V =>
      P043AlternatingTwoProjection.project T) he
  hproject.trans (P043AlternatingTwoProjection.project_alternating (s.2.val.val p z))

private theorem p043OriginalCapProjectReadProof :
    p043_cap_two_slots_whole_type% (@capProjectByRestriction.{u}) :=
  @capProjectByRestriction.{u}

p043_cap_observe "old_project_read"
theorem old_project_read :
    p043_cap_two_slots_whole_type% (@p043OriginalCapProjectReadProof.{u}) :=
  @p043OriginalCapProjectReadProof.{u}

p043_cap_observe "old_project_read_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCapProjectReadProof
  let publicInfo ← Lean.getConstInfo ``old_project_read
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original cap projection read must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Cap projection read alias changed its full type or universe parameters"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Cap projection read alias is not the unapplied whole private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "delta", "mu", "s", "i", "z", "hz"]
  let mut rest := publicInfo.type
  for idx in List.range expectedNames.size do
    let .forallE name _ body info := rest.consumeMData |
      throwError "Cap projection read is missing an original argument"
    unless info == (if idx == 3 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default) do
      throwError "Cap projection read changed original argument explicitness"
    if idx != 3 then
      unless name == Lean.Name.mkSimple expectedNames[idx]! do
        throwError "Cap projection read changed original argument name or order"
    rest := body
  -- The original range explicitly permits letI CS; inferred proof types may
  -- also retain the same local point alias. Inspect only these leading lets.
  let mut result := rest.consumeMData
  for _ in List.range 32 do
    match result with
    | .letE _ _ value body _ => result := (body.instantiate1 value).consumeMData
    | _ => pure ()
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Cap projection read lost the original complete equality"
  pure ()

p043_cap_observe "old_project_read_literal_original_api"
#check (fun (s : (Chan).TargetCore) (i) (z : NativeE 4)
    (hz : letI := CS; z∈(C i).target) =>
  (old_project_read x d n S hS hAb anchor hn w D26 delta mu s i z hz :
    letI := CS
    P043AlternatingTwoProjection.project
      ((oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val i z)=
      s.2.val.val (P043RotationRestrictedCore.pointIndex (𝓡 4) C i z hz) z))

p043_cap_observe "old_selfDual_private"
private def capSelfDualByProjection (s : (Chan).TargetCore) (i) (z : NativeE 4)
    (hz : letI := CS; z∈(C i).target) :=
  letI := CS
  let p := P043RotationRestrictedCore.pointIndex (𝓡 4) C i z hz
  let hp : z∈(Cs p).target :=
    P043RotationRestrictedCore.pointIndex_target (𝓡 4) C G zeroLaw addLaw orbitLaw i z hz
  let hs := s.2.property p z hp
  let hactual :=
    (P039CalibratedHodge.starOperator_actual nativeBasis V ((g).tensor i z)
      (s.2.val.val p z)).symm.trans hs
  let hread := old_project_read x d n S hS hAb anchor hn w D26 delta mu s i z hz
  let hHodge := congrArg
    (fun T : NativeE 4 [⋀^Fin 2]→L[ℝ]V => calibratedHodge nativeBasis ((g).tensor i z) 1 T) hread
  hHodge.trans (hactual.trans hread.symm)

private theorem p043OriginalCapOldSelfDualProof :
    p043_cap_two_slots_whole_type% (@capSelfDualByProjection.{u}) :=
  @capSelfDualByProjection.{u}

p043_cap_observe "old_selfDual"
theorem old_selfDual :
    p043_cap_two_slots_whole_type% (@p043OriginalCapOldSelfDualProof.{u}) :=
  @p043OriginalCapOldSelfDualProof.{u}

p043_cap_observe "old_selfDual_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCapOldSelfDualProof
  let publicInfo ← Lean.getConstInfo ``old_selfDual
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original cap self-duality must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Cap self-duality alias changed its full type or universe parameters"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Cap self-duality alias is not the unapplied whole private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "delta", "mu", "s", "i", "z", "hz"]
  let mut rest := publicInfo.type
  for idx in List.range expectedNames.size do
    let .forallE name _ body info := rest.consumeMData |
      throwError "Cap self-duality is missing an original argument"
    unless info == (if idx == 3 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default) do
      throwError "Cap self-duality changed original argument explicitness"
    if idx != 3 then
      unless name == Lean.Name.mkSimple expectedNames[idx]! do
        throwError "Cap self-duality changed original argument name or order"
    rest := body
  -- The original range explicitly permits letI CS; inferred proof types may
  -- also retain the same local point alias. Inspect only these leading lets.
  let mut result := rest.consumeMData
  for _ in List.range 32 do
    match result with
    | .letE _ _ value body _ => result := (body.instantiate1 value).consumeMData
    | _ => pure ()
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Cap self-duality lost the original complete equality"
  pure ()

p043_cap_observe "old_selfDual_literal_original_api"
#check (fun (s : (Chan).TargetCore) (i) (z : NativeE 4)
    (hz : letI := CS; z∈(C i).target) =>
  (old_selfDual x d n S hS hAb anchor hn w D26 delta mu s i z hz :
    letI := CS
    calibratedHodge nativeBasis ((g).tensor i z) 1
      (P043AlternatingTwoProjection.project
        ((oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val i z))=
      P043AlternatingTwoProjection.project
        ((oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val i z)))


#print axioms p043OriginalCapOldSelfDualProof
#print axioms old_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPositiveSelfDual

end
end P043N04CapTargetAssemblyPart7

