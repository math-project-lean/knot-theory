import P043TargetOrderedCoordinateRead

set_option linter.unusedSectionVars false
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

p043_original_target_observe "core_add_of_inferred_private"
private def p043OriginalCoreAddProof
    (h0 : ∀i z,u.scalar i z=s.scalar i z+t.scalar i z)
    (h2 : ∀i z,u.two i z=s.two i z+t.two i z) :=
  show (_ : Prop) from
    @Prod.ext _ _
      (core x d n S hS hAb anchor hn w pos hR u hu0 hu2 hud)
      (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd+
        core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd)
      (by
        apply NativeCompactCore.ext_on
        intro i z hz
        apply ContinuousMultilinearMap.ext
        intro v
        apply (e i).injective
        change e i ((core x d n S hS hAb anchor hn w pos hR u hu0 hu2 hud).1.val i z v)=
          e i ((core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).1.val i z v+
            (core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd).1.val i z v)
        have huRead := core_scalar_read x d n S hS hAb anchor hn w pos hR u hu0 hu2 hud i z hz v
        have hsRead := core_scalar_read x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd i z hz v
        have htRead := core_scalar_read x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd i z hz v
        have hScalar := h0 ((p043_linear_original_Q% w).D7.charts.finite.index i) z
        have hInputs := congrArg₂ (fun (left right : AdjointModel) => left+right) hsRead htRead
        have hMap := map_add (e i)
          ((core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).1.val i z v)
          ((core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd).1.val i z v)
        exact huRead.trans (hScalar.trans (hInputs.symm.trans hMap.symm))
        )
      (by
        apply Subtype.ext
        apply NativeCompactCore.ext_on
        intro i z hz
        apply ContinuousAlternatingMap.ext
        intro v
        change (core x d n S hS hAb anchor hn w pos hR u hu0 hu2 hud).2.val.val i z v=
          (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).2.val.val i z v+
          (core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd).2.val.val i z v
        have huRead := DFunLike.congr_fun
          (core_two_read x d n S hS hAb anchor hn w pos hR u hu0 hu2 hud i z hz) v
        have hsRead := DFunLike.congr_fun
          (core_two_read x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd i z hz) v
        have htRead := DFunLike.congr_fun
          (core_two_read x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd i z hz) v
        have hField := congrArg (e i).symm
          (DFunLike.congr_fun (h2 ((p043_linear_original_Q% w).D7.charts.finite.index i) z) v)
        have hMap := map_add (e i).symm
          (s.two ((p043_linear_original_Q% w).D7.charts.finite.index i) z v)
          (t.two ((p043_linear_original_Q% w).D7.charts.finite.index i) z v)
        have hInputs := congrArg₂ (fun left right => left+right) hsRead htRead
        exact huRead.trans (hField.trans (hMap.trans hInputs.symm))
        )

p043_original_target_observe "core_add_of"
theorem core_add_of :
    p043_original_scalar_whole_type% (@p043OriginalCoreAddProof.{u}) :=
  @p043OriginalCoreAddProof.{u}

p043_original_target_observe "core_add_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCoreAddProof
  let aliasInfo ← Lean.getConstInfo ``core_add_of
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original target core add must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Original target core add alias changed the full inferred type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Original target core add alias is not the unapplied private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR",
      "s", "t", "u", "hs0", "ht0", "hu0", "hs2", "ht2", "hu2", "hsd", "htd", "hud", "h0", "h2"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for name in expectedNames do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Original target core add has missing original binders"
    unless actual == Lean.Name.mkSimple name && bi == Lean.BinderInfo.default do
      throwError "Original target core add changed the original binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Original target core add result is not the complete equality"
  let originalCoreArgs? : Lean.Expr → Option (Array Lean.Expr) := fun termExpr => Id.run do
    let termExpr := termExpr.consumeMData
    if !termExpr.getAppFn.isConstOf ``core then return none
    let args := termExpr.getAppArgs
    if args.size != 15 then return none
    for idx in [:11] do
      if args[idx]!.consumeMData != Lean.Expr.bvar (24-idx) then return none
    return some ((args.extract 11 15).map Lean.Expr.consumeMData)
  unless originalCoreArgs? result.getAppArgs[1]! ==
      some #[Lean.Expr.bvar 11, Lean.Expr.bvar 8, Lean.Expr.bvar 5, Lean.Expr.bvar 2] do
    throwError "Original target core add changed original u or its scalar/two/self-duality witnesses"
  let rhs := result.getAppArgs[2]!.consumeMData
  unless rhs.getAppFn.isConstOf ``HAdd.hAdd && rhs.getAppArgs.size == 6 do
    throwError "Original target core add lost the original right-hand core addition"
  unless originalCoreArgs? rhs.getAppArgs[4]! ==
      some #[Lean.Expr.bvar 13, Lean.Expr.bvar 10, Lean.Expr.bvar 7, Lean.Expr.bvar 4] &&
      originalCoreArgs? rhs.getAppArgs[5]! ==
      some #[Lean.Expr.bvar 12, Lean.Expr.bvar 9, Lean.Expr.bvar 6, Lean.Expr.bvar 3] do
    throwError "Original target core add changed original s/t order or their scalar/two/self-duality witnesses"
  pure ()

p043_original_target_observe "core_add_original_type_readback"
#check (fun (h0 : ∀i z,u.scalar i z=s.scalar i z+t.scalar i z)
    (h2 : ∀i z,u.two i z=s.two i z+t.two i z) =>
  (core_add_of x d n S hS hAb anchor hn w pos hR s t u hs0 ht0 hu0 hs2 ht2 hu2 hsd htd hud h0 h2 :
    core x d n S hS hAb anchor hn w pos hR u hu0 hu2 hud=
      core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd+
      core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd))
#print axioms p043OriginalCoreAddProof



end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget

end
end P043N04OriginalTargetAssemblyPart5
