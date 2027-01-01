import P053KernelApplication
import P037DeferredProofConversion
import P043IncomingActualTwoInclusion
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
attribute [local instance] givenCylinderGroup givenCylinderProduct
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

section

p043_original_cylinder_observe "cylinder_002_old_scalar_whole_private"
private def p043IncomingWholeOldScalarProof (delta mu : ℝ)
    (s : Analytic.A07.targetCore S hS R0 Ra) :=
  P043GlobalRefinementTargetReadback.old_downOrdered
    x d S hS hAb anchor D26 J C cv F h0 ha ht D
    (targetLinear x d n S hS hAb anchor hR tau hn w Ra R2 R0 s).1
    (target_scalar_signed x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26 s)

p043_original_cylinder_observe "cylinder_002_old_scalar"
theorem old_scalar : p043_cylinder_whole_type% (@p043IncomingWholeOldScalarProof.{u}) :=
  @p043IncomingWholeOldScalarProof.{u}

p043_original_cylinder_observe "cylinder_002_old_scalar_original_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043IncomingWholeOldScalarProof
  let aliasInfo ← Lean.getConstInfo ``old_scalar
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original incoming scalar readback must remain an ordinary theorem"
  let describe (e : Lean.Expr) : Lean.Json :=
    let fields := match e with
      | .bvar i => [("kind", Lean.toJson "bvar"), ("index", Lean.toJson i)]
      | .fvar i => [("kind", Lean.toJson "fvar"), ("name", Lean.toJson i.name.toString)]
      | .mvar i => [("kind", Lean.toJson "mvar"), ("name", Lean.toJson i.name.toString)]
      | .sort l => [("kind", Lean.toJson "sort"), ("level", Lean.toJson (toString l))]
      | .const n ls => [("kind", Lean.toJson "const"), ("name", Lean.toJson n.toString),
          ("levels", Lean.toJson (ls.map toString))]
      | .app _ _ => [("kind", Lean.toJson "app")]
      | .lam n _ _ bi => [("kind", Lean.toJson "lam"), ("name", Lean.toJson n.toString),
          ("binder_info", Lean.toJson (reprStr bi))]
      | .forallE n _ _ bi => [("kind", Lean.toJson "forall"), ("name", Lean.toJson n.toString),
          ("binder_info", Lean.toJson (reprStr bi))]
      | .letE n _ _ _ nd => [("kind", Lean.toJson "let"), ("name", Lean.toJson n.toString),
          ("non_dependent", Lean.toJson nd)]
      | .lit l => [("kind", Lean.toJson "literal"), ("value", Lean.toJson (reprStr l))]
      | .mdata _ _ => [("kind", Lean.toJson "mdata")]
      | .proj n i _ => [("kind", Lean.toJson "projection"), ("name", Lean.toJson n.toString),
          ("index", Lean.toJson i)]
    Lean.Json.mkObj (fields ++ [("hash64_not_sha256", Lean.toJson (toString e.hash))])
  let leaf (path reason : String) (a b : Lean.Expr) : Lean.Json :=
    Lean.Json.mkObj [("path", Lean.toJson path), ("reason", Lean.toJson reason),
      ("private_node", describe a), ("alias_node", describe b)]
  let rec firstDiff (fuel : Nat) (path : String) (a b : Lean.Expr) : Lean.Json :=
    if a == b then leaf path "raw_equal" a b else
    match fuel with
    | 0 => leaf path "bounded_depth_limit" a b
    | fuel+1 =>
      match a, b with
      | .app af aa, .app bf ba =>
        if af != bf then firstDiff fuel (path ++ ".function") af bf
        else firstDiff fuel (path ++ ".argument") aa ba
      | .forallE na ta ba ia, .forallE nb tb bb ib
      | .lam na ta ba ia, .lam nb tb bb ib =>
        if na != nb || ia != ib then leaf path "binder_name_or_kind" a b
        else if ta != tb then firstDiff fuel (path ++ ".binder_type") ta tb
        else firstDiff fuel (path ++ ".body") ba bb
      | .letE na ta va ba da, .letE nb tb vb bb db =>
        if na != nb || da != db then leaf path "let_name_or_kind" a b
        else if ta != tb then firstDiff fuel (path ++ ".let_type") ta tb
        else if va != vb then firstDiff fuel (path ++ ".let_value") va vb
        else firstDiff fuel (path ++ ".let_body") ba bb
      | .mdata _ ea, .mdata _ eb =>
        if ea == eb then leaf path "metadata_difference" a b
        else firstDiff fuel (path ++ ".metadata_body") ea eb
      | .proj na ia ea, .proj nb ib eb =>
        if na != nb || ia != ib then leaf path "projection_name_or_index" a b
        else firstDiff fuel (path ++ ".projection_body") ea eb
      | _, _ => leaf path "constructor_or_leaf_difference" a b
  pure ()
  -- Canonicalize universe expressions only; preserve every term constructor and endpoint.
  let normalizeUniverseLevels (e : Lean.Expr) : Lean.Expr :=
    Lean.Expr.replace (fun
      | .sort l => some (.sort (Lean.Level.normalize l))
      | .const n ls => some (.const n (ls.map Lean.Level.normalize))
      | _ => none) e
  let privateCanonical := normalizeUniverseLevels privateInfo.type
  let aliasCanonical := normalizeUniverseLevels aliasInfo.type
  pure ()
  unless aliasCanonical == privateCanonical && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Original incoming scalar readback changed the full structural type after only universe normalization or its universe parameters"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Original incoming scalar readback is not the exact private proof constant"
  let expectedNames : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "pos", "anchor", "hR", "tau", "hn", "w", "Ra", "R2", "R0", "D26", "delta", "mu", "s"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Original incoming scalar readback has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Original incoming scalar readback changed the NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Original incoming scalar readback changed original binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Original incoming scalar readback is not an equality after all original binders"
  pure ()

#print axioms p043IncomingWholeOldScalarProof

end



end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingTargetReadback

end
end P043GlobalOriginalForwardEnergyAssemblyPart2
