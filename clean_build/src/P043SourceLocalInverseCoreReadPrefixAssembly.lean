import P043SourceLocalInversePrefixAssembly01
import P043CompactCapsOriginalSourceLinearity
import P043CompactCapsOneAdd

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactCapsLinear; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! Linearity and actual selected-chart reading of the two-cap compact column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001.actualTwoCapAttachment_compactSpace
    x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

variable (a b : CapPair x d n S hS hAb anchor hn w D26)

/- Reuse the exact original product scalar dictionary from the fixed source-linearity helper. -/
attribute [local instance] p043OriginalCapPairSMul

/-- Fixed commuting real scalars applied to one already proved pointwise equality. -/
private theorem p043CompactCapsScaleSMul
    (cutoff scalar : ℝ) {scaled original : E4 →L[ℝ] AdjointModel}
    (h : scaled=scalar • original) :
    cutoff • scaled=scalar • (cutoff • original) :=
  (congrArg (fun v : E4 →L[ℝ] AdjointModel => cutoff • v) h).trans
    (smul_comm cutoff scalar original)

set_option maxHeartbeats 800000 in
p043_local_caps_observe "one_smul_full_command"
theorem one_smul (c : ℝ) (i : Normalized809Index x d n S) (z : E4) :
    one x d n S hS hAb anchor hn w pos hR D26 (c•a).1 (c•a).2 i z=
      c•one x d n S hS hAb anchor hn w pos hR D26 a.1 a.2 i z := by
  run_tac do
    let actualOptions ← Lean.getOptions
    let actualContext ← readThe Lean.Core.Context
    let actualHeartbeats ← IO.getNumHeartbeats
    pure ()
    unless Lean.maxHeartbeats.get actualOptions == 800000 && actualContext.maxHeartbeats == 800000000 do
      throwError "P043 scalar retry did not receive the explicitly bounded 800000-heartbeat context"
  unfold one P043RotationCanonicalSection.multipliedOne
  exact p043CompactCapsScaleSMul
    (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
      ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)) c
    (P043RotationCanonicalSection.canonicalOne_smul_of
      (x := x) (d := d) (n := n) (S := S) (hn := hn)
      (β := w.Q.D7.charts.beta)
      («D» := originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
      (I := P043RotationCapSources.Index x d n)
      (index := P043RotationCapSources.index x d n S)
      (source x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
      (source x d n S hS hAb anchor hn w pos hR D26 (c•a).1 (c•a).2)
      c (source_one_smul x d n S hS hAb anchor hn w pos hR D26 a c) i z)

p043_local_caps_observe "core_read_whole_original_private"
private def p043CompactCapsWholeCoreReadProof (i : w.Q.D7.native.Chart) (z : E4)
    (hz : z∈w.Q.D7.native.domain i) (v : Fin 1→E4) := by
    have hstart := congrArg
      (fun C : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 =>
        e i (C.val i z v))
      (Eq.refl (core x d n S hS hAb anchor hn w pos hR D26 a.1 a.2))
    have h := P043RotationSelectedCore.core_read x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
      (one x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
      (one_smooth x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
      (one_covariant x d n S hS hAb anchor hn w pos hR D26 a.1 a.2)
      univ isCompact_univ (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z hz v
    have hfinish := Eq.refl
      (one x d n S hS hAb anchor hn w pos hR D26 a.1 a.2 (w.Q.D7.charts.finite.index i) z (v 0))
    exact hstart.trans (h.trans hfinish)

p043_local_caps_observe "core_read_whole_public"
theorem core_read :
    p043_local_caps_whole_type% (@p043CompactCapsWholeCoreReadProof.{u}) :=
  @p043CompactCapsWholeCoreReadProof.{u}

p043_local_caps_observe "core_read_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CompactCapsWholeCoreReadProof
  let aliasInfo ← Lean.getConstInfo ``core_read
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original cap core read must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Whole cap core read changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Whole cap core read value is not the unapplied private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "a", "i", "z", "hz", "v"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Whole cap core read has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Whole cap core read changed the original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Whole cap core read changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Whole cap core read result is not the complete equality"
  let isOriginalPairProjection : Lean.Expr → Nat → Bool := fun termExpr idx =>
    match termExpr.consumeMData with
    | .proj name field value => name == ``Prod && field == idx && value.consumeMData == Lean.Expr.bvar 4
    | otherExpr => otherExpr.getAppFn.isConstOf (if idx == 0 then ``Prod.fst else ``Prod.snd) &&
        otherExpr.getAppArgs.size == 3 && otherExpr.getAppArgs.back!.consumeMData == Lean.Expr.bvar 4
  let isOriginalCapArguments : Lean.Expr → Bool := fun termExpr => Id.run do
    let args := termExpr.getAppArgs
    if args.size != 15 then return false
    for idx in [:13] do
      if args[idx]!.consumeMData != Lean.Expr.bvar (17 - idx) then return false
    return isOriginalPairProjection args[13]! 0 && isOriginalPairProjection args[14]! 1
  let exactAppsStart ← IO.monoMsNow
  let cores := P043LocalCapsExactAppsMemo.exactApps ``core result.getAppArgs[1]!
  let exactAppsCoreEnd ← IO.monoMsNow
  let ones := P043LocalCapsExactAppsMemo.exactApps ``one result.getAppArgs[2]!
  let exactAppsOneEnd ← IO.monoMsNow
  pure ()
  unless cores.size == 1 && cores.all isOriginalCapArguments do
    throwError "Whole cap core read lost the exact original core and both original cap arguments on the left"
  unless ones.size == 1 && ones.all isOriginalCapArguments do
    throwError "Whole cap core read lost the exact original one and both original cap arguments on the right"
  pure ()

p043_local_caps_observe "core_read_original_full_type_readback"
#check (fun (i : w.Q.D7.native.Chart) (z : E4)
    (hz : z∈w.Q.D7.native.domain i) (v : Fin 1→E4) =>
  (core_read x d n S hS hAb anchor hn w pos hR D26 a i z hz v :
    e i ((core x d n S hS hAb anchor hn w pos hR D26 a.1 a.2).val i z v)=
      one x d n S hS hAb anchor hn w pos hR D26 a.1 a.2 (w.Q.D7.charts.finite.index i) z (v 0)))
#print axioms p043CompactCapsWholeCoreReadProof
#print axioms core_read

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps

end
end SourceAssemblyPart7
end P043SourceLocalInverseAssemblyPart1
