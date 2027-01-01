import P043N04CapTargetSourceCoreAssembly
set_option maxErrors 1

/-! Original outgoing cap all-slots equality after the normally checked stable
source/core definitions. The actual public namespace and APIs are retained. -/


/-! Diagnostic observation of this actual declaration binder only. The term
and its expected type pass unchanged to the ordinary term elaborator. -/
namespace P043CapActualBinderContext
open Lean Meta Elab Term
private def recordContext (label phase : String) (term : Syntax)
    (expectedType? : Option Expr) (result? : Option Expr := none) : TermElabM Unit := do
  pure ()
syntax (name := p043CapContext) "p043_cap_actual_context% " str term:max : term
@[term_elab p043CapContext]
def elabActualContext : TermElab := fun stx expectedType? => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  recordContext label "before" stx[2] expectedType?
  try
    if label == "OriginalSupplier" then
      -- Infer the same original supplier without using the target proposition
      -- for application inference; ordinary expected-type conversion follows.
      let result ← elabTerm stx[2] none
      recordContext label "inferred_returned" stx[2] expectedType? (some result)
      let inferred ← instantiateMVars (← inferType result)
      let expected ← expectedType?.mapM instantiateMVars
      pure ()
      let checked ← ensureHasType expectedType? result
      recordContext label "converted" stx[2] expectedType? (some checked)
      return checked
    else
      let result ← elabTerm stx[2] expectedType?
      recordContext label "returned" stx[2] expectedType? (some result)
      return result
  finally
    recordContext label "after" stx[2] expectedType?
end P043CapActualBinderContext

namespace P043CapWholeGuardMemo
open Lean

private abbrev Cache := ExprStructMap Bool

/-- Preserve the exact structural constant predicate, visiting shared subtrees once. -/
private def mentionsAux (wanted : Name) (e : Expr) (cache : Cache) : Bool × Cache :=
  if let some hit := cache[ExprStructEq.mk e]? then
    (hit, cache)
  else
    let result : Bool × Cache :=
      match e with
      | .const name _ => (name == wanted, cache)
      | .app f a =>
        let (left, cache) := mentionsAux wanted f cache
        if left then (true, cache) else mentionsAux wanted a cache
      | .lam _ type body _ | .forallE _ type body _ =>
        let (left, cache) := mentionsAux wanted type cache
        if left then (true, cache) else mentionsAux wanted body cache
      | .letE _ type value body _ =>
        let (first, cache) := mentionsAux wanted type cache
        if first then (true, cache) else
          let (second, cache) := mentionsAux wanted value cache
          if second then (true, cache) else mentionsAux wanted body cache
      | .mdata _ body => mentionsAux wanted body cache
      | .proj _ _ body => mentionsAux wanted body cache
      | _ => (false, cache)
    (result.1, result.2.insert (ExprStructEq.mk e) result.1)
termination_by structural e

def mentions (wanted : Name) (e : Expr) : Bool :=
  (mentionsAux wanted e {}).1

end P043CapWholeGuardMemo

/-! Preserved helper module: P043RotationOutgoingPhysicalTargetSource. -/
section P043N04CapTargetAssemblyPart5


/-! The actual physical outgoing channel core supplies its full original
outgoing SOURCE section. Signed covariance is derived from the finite
quotient core and the proved restriction inverse; it is not an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG26CanonicalFibre
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates P043RotationOutgoingPhysicalSource
open P043RotationOutgoingCapSource NativeTargetJets

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [p043OriginalNeZero : NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor (p043_linear_original_B% w)
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor (p043_linear_original_B% w) hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor (p043_linear_original_B% w) hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn (p043_linear_original_B% w)
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor (p043_linear_original_B% w) hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor (p043_linear_original_B% w) hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor (p043_linear_original_B% w) hS
variable (delta mu : ℝ)
local notation "Chan" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor (p043_linear_original_B% w) D26 delta mu

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)

section P043OutgoingTargetAllSlotsBudget
-- CP363: exact original full equality with an explicitly typed private theorem.
-- Reuse the original supplier directly; preserve both literal endpoints and the narrow budget.
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

private theorem p043OriginalCapTwoAllSlotsProof (s : p043_cap_actual_context% "Chan.TargetCore" ((Chan).TargetCore))
    (q : actual962FullPiece x d n) (z : E4) (v : Fin 2→E4) :
    p043_cap_actual_context% "OriginalEquality"
      ((sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).two q z v =
        P043RotationOutgoingTensorSource.ordered x d n S hS hAb anchor hn w
          (oldTwo x d n S hS hAb anchor hn w D26 delta mu s) q z v) :=
  p043_cap_actual_context% "OriginalSupplier"
    (@P043RotationOutgoingTargetSource.two_all_slots.{u} x d n p043OriginalNeZero S hS hAb anchor hn w
      (@oldTwo.{u} x d n p043OriginalNeZero S hS hAb anchor hn w D26 delta mu s)
      (@oldTwo_alternating.{u} x d n p043OriginalNeZero S hS hAb anchor hn w D26 delta mu s) q z v)

p043_cap_observe "two_all_slots"
theorem two_all_slots :
    p043_cap_two_slots_whole_type% (@p043OriginalCapTwoAllSlotsProof.{u}) :=
  @p043OriginalCapTwoAllSlotsProof.{u}

p043_cap_observe "two_all_slots_whole_guard"
run_cmd do
  let guardStarted ← IO.monoMsNow
  let privateInfo ← Lean.getConstInfo ``p043OriginalCapTwoAllSlotsProof
  let publicInfo ← Lean.getConstInfo ``two_all_slots
  let publicValue ← match publicInfo with
    | .thmInfo value => pure value.value
    | _ => throwError "Original cap two_all_slots must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Cap all-slots alias changed the whole original type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Cap all-slots alias is not the whole original proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "delta", "mu", "pos", "hR", "s", "q", "z", "v"]
  let mut rest := publicInfo.type
  for idx in List.range expectedNames.size do
    let .forallE name _ body info := rest.consumeMData |
      throwError "Cap all-slots alias has missing original arguments"
    unless info == (if idx == 3 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default) do
      throwError "Cap all-slots alias changed an original implicit binder"
    if idx != 3 then
      unless name == Lean.Name.mkSimple expectedNames[idx]! do
        throwError "Cap all-slots alias changed original argument name or order"
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Cap all-slots result is not the original full equality"
  let mentions := P043CapWholeGuardMemo.mentions
  unless mentions ``sourceSection (result.getAppArgs[1]!) do
    throwError "Cap all-slots lost the original physical sourceSection endpoint"
  unless mentions ``P043RotationOutgoingTensorSource.ordered (result.getAppArgs[2]!) do
    throwError "Cap all-slots lost the original ordered oldTwo endpoint"
  pure ()

p043_cap_observe "two_all_slots_original_type_readback"
#check (fun (s : (Chan).TargetCore) (q : actual962FullPiece x d n)
    (z : E4) (v : Fin 2→E4) =>
  (two_all_slots x d n S hS hAb anchor hn w D26 delta mu pos hR s q z v :
    (sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).two q z v =
      P043RotationOutgoingTensorSource.ordered x d n S hS hAb anchor hn w
        (oldTwo x d n S hS hAb anchor hn w D26 delta mu s) q z v))

#print axioms p043OriginalCapTwoAllSlotsProof

end P043OutgoingTargetAllSlotsBudget

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.oldTwo_alternating
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.sourceSection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.two_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource
end

end P043N04CapTargetAssemblyPart5
