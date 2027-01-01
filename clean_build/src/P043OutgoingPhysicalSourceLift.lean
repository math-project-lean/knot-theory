import P043RotationOutgoingCapSource
import P043RotationRestrictedSigned
import P053E29OriginalLocalCore
import P043OutgoingPhysicalChannel
import P043RotationOutgoingPhysicalSourceBase

-- P043_SPLIT_OBSERVATION_BEGIN main.imports_loaded
-- P043_SPLIT_OBSERVATION_END main.imports_loaded

/-! The actual physical outgoing channel core supplies its full original
outgoing SOURCE section. Signed covariance is derived from the finite
quotient core and the proved restriction inverse; it is not an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 950000
set_option maxHeartbeats 7200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG26CanonicalFibre
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 (𝓡 4) Cs G D q

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)

set_option maxHeartbeats 5000000 in
def sourceSection (s : QuotientCapCore x d n S hS hAb anchor hn w D26 1) :
    SourceSection x d n S hn w.Q.D7.charts.beta
      (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
      (actual962FullPiece x d n) Sum.inl := by
  let c : P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 1 :=
    oldCore (r := 1) x d n S hS hAb anchor hn w D26 s
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let goals ← Lean.Elab.Tactic.getGoals
      unless goals.length == 1 do
        Lean.throwError "P043 outgoing original Expr: expected exactly one goal"
      let goal ← Lean.Elab.Tactic.getMainGoal
      let target ← Lean.instantiateMVars (← goal.getType)
      let sectionName : Lean.Name :=
        `KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSection
      unless target.consumeMData.getAppFn.isConstOf sectionName &&
          target.consumeMData.getAppArgs.size == 9 do
        Lean.throwError "P043 outgoing original Expr: expected the original full SourceSection goal"
      let cDecl ← Lean.Meta.getLocalDeclFromUserName `c
      let some cRaw := cDecl.value? true |
        Lean.throwError "P043 outgoing original Expr: original c is not a local let"
      let cValue ← Lean.instantiateMVars cRaw
      let coreArgs := cValue.consumeMData.getAppArgs
      let .const actualCoreName levels := cValue.consumeMData.getAppFn |
        Lean.throwError "P043 outgoing original Expr: c is not a constant application"
      let coreName : Lean.Name :=
        `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.oldCore
      let signedName : Lean.Name :=
        `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.oldCore_signed
      let parentName : Lean.Name :=
        `KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapSource.sourceSection
      unless actualCoreName == coreName && coreArgs.size == 13 do
        Lean.throwError "P043 outgoing original Expr: wrong oldCore name or application arity"
      if target.hasMVar || cValue.hasMVar then
        Lean.throwError "P043 outgoing original Expr: unresolved original expression or universe metavariable"
      let coreInfo ← Lean.getConstInfo coreName
      let signedInfo ← Lean.getConstInfo signedName
      let parentInfo ← Lean.getConstInfo parentName
      match coreInfo with
      | .defnInfo _ => pure ()
      | _ => Lean.throwError "P043 outgoing original Expr: oldCore is not the existing definition"
      match signedInfo with
      | .thmInfo _ => pure ()
      | _ => Lean.throwError "P043 outgoing original Expr: oldCore_signed is not the existing theorem"
      match parentInfo with
      | .defnInfo _ => pure ()
      | _ => Lean.throwError "P043 outgoing original Expr: parent sourceSection is not the existing definition"
      unless levels.length == 1 && coreInfo.levelParams.length == 1 &&
          signedInfo.levelParams.length == 1 && parentInfo.levelParams.length == 1 do
        Lean.throwError "P043 outgoing original Expr: unexpected constant universe arity"
      let checkTelescope (info : Lean.ConstantInfo) (isParent : Bool) : Lean.MetaM Unit := do
        let names : Array String := if isParent then
          #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "s", "hs"]
          else #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "r", "s"]
        let mut rest := info.type
        for idx in List.range names.size do
          let .forallE name domain body bi := rest.consumeMData |
            Lean.throwError "P043 outgoing original Expr: missing original telescope binder"
          let expectedBi : Lean.BinderInfo := if idx == 3 then .instImplicit
            else if !isParent && idx == 11 then .implicit else .default
          unless bi == expectedBi do
            Lean.throwError "P043 outgoing original Expr: original binder kind differs"
          if idx != 3 then
            unless name == Lean.Name.mkSimple (names[idx]!) do
              Lean.throwError "P043 outgoing original Expr: original binder name/order differs"
          else
            let domainView := domain.consumeMData
            let domainArgs := domainView.getAppArgs
            unless domainView.getAppFn.isConstOf ``NeZero && domainArgs.size == 3 &&
                domainArgs[0]!.consumeMData.isConstOf ``Nat do
              Lean.throwError "P043 outgoing original Expr: expected the original Nat NeZero binder"
            let .bvar nIndex := domainArgs[2]!.consumeMData |
              Lean.throwError "P043 outgoing original Expr: NeZero binder does not reference n"
            unless nIndex == 0 do
              Lean.throwError "P043 outgoing original Expr: NeZero binder references a different parameter"
          rest := body
        match rest.consumeMData with
        | .forallE .. => Lean.throwError "P043 outgoing original Expr: extra telescope binder"
        | _ => pure ()
        if isParent then
          unless rest.consumeMData.getAppFn.isConstOf sectionName &&
              rest.consumeMData.getAppArgs.size == 9 do
            Lean.throwError "P043 outgoing original Expr: parent result is not the original full SourceSection"
      checkTelescope coreInfo false
      checkTelescope signedInfo false
      checkTelescope parentInfo true
      for (idx, name) in
          [(0, "x"), (1, "d"), (2, "n"), (4, "S"), (5, "hS"), (6, "hAb"),
           (7, "anchor"), (8, "hn"), (9, "w"), (10, "D26"), (12, "s")] do
        let localDecl ← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple name)
        let .fvar actualId := coreArgs[idx]!.consumeMData |
          Lean.throwError "P043 outgoing original Expr: original argument is not a local variable"
        unless actualId == localDecl.fvarId do
          Lean.throwError "P043 outgoing original Expr: oldCore argument is not the original local variable"
      let .fvar instanceId := coreArgs[3]!.consumeMData |
        Lean.throwError "P043 outgoing original Expr: original NeZero argument is not a local instance"
      let lctx ← Lean.MonadLCtx.getLCtx
      let some instanceDecl := lctx.find? instanceId |
        Lean.throwError "P043 outgoing original Expr: original NeZero instance is missing"
      let instanceType ← Lean.instantiateMVars instanceDecl.type
      let instanceArgs := instanceType.consumeMData.getAppArgs
      unless instanceType.consumeMData.getAppFn.isConstOf ``NeZero && instanceArgs.size == 3 &&
          instanceArgs[0]!.consumeMData.isConstOf ``Nat do
        Lean.throwError "P043 outgoing original Expr: original instance is not Nat NeZero"
      let nDecl ← Lean.Meta.getLocalDeclFromUserName `n
      let .fvar instanceN := instanceArgs[2]!.consumeMData |
        Lean.throwError "P043 outgoing original Expr: instance does not use the original local n"
      unless instanceN == nDecl.fvarId do
        Lean.throwError "P043 outgoing original Expr: instance n differs"
      unless ← Lean.Meta.isDefEq coreArgs[11]! (Lean.mkNatLit 1) do
        Lean.throwError "P043 outgoing original Expr: original rank is not one"
      let posDecl ← Lean.Meta.getLocalDeclFromUserName `pos
      let hRDecl ← Lean.Meta.getLocalDeclFromUserName `hR
      let hc := Lean.mkAppN (Lean.mkConst signedName levels) coreArgs
      let parentArgs := #[coreArgs[0]!, coreArgs[1]!, coreArgs[2]!, coreArgs[3]!,
        coreArgs[4]!, coreArgs[5]!, coreArgs[6]!, coreArgs[7]!, coreArgs[8]!, coreArgs[9]!,
        Lean.mkFVar posDecl.fvarId, Lean.mkFVar hRDecl.fvarId, coreArgs[10]!,
        cValue, hc]
      let produced := Lean.mkAppN (Lean.mkConst parentName levels) parentArgs
      if produced.hasMVar then
        Lean.throwError "P043 outgoing original Expr: unresolved produced expression or universe metavariable"
      let producedType ← Lean.Meta.inferType produced
      unless ← Lean.Meta.isDefEq producedType target do
        Lean.throwError "P043 outgoing original Expr: produced type differs from the original full goal"
      Lean.Elab.Tactic.closeMainGoal `p043_original_outgoing_source_section produced

#print axioms sourceSection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource
end
