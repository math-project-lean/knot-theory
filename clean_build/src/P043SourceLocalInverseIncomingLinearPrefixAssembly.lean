import P037DeferredProofConversion
import P043SumElimPointwiseTransport
import P043SumElimTransport
import P043ProductSumElimPointwiseTransport
import P043CapProductUnionOneOperationTransport
import P043SourceCapsAssembly
import P043CapOutgoingFieldRead
import P043SourceLocalInverseFullDataLinearityPrefixAssembly
import P043SourceLocalInversePrefixAssembly01

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactToIncomingLinear; exact post-import bytes follow. -/
section SourceAssemblyPart10

/-! Literal linear map for the actual incoming gC inverse column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart)
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle P037OriginalFlat
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (a : incomingCapBall)

p043_full_data_linearity_observe "incoming_linear_001_core_read"
theorem core_read (s : Core) (i : Unit) (z : E4) :
    (core x d n S hS hAb anchor hn w pos hR D26 s a).val i z=
      P043RotationIncomingCompactInverse.value n x d S hS hAb anchor hn w.Q.D7.charts.beta QF
        (fullData x d n S hS hAb anchor hn w pos hR s) a g z := by
  run_tac do
    let observe (stage : String) : Lean.Elab.Tactic.TacticM Unit := do
      pure ()
    observe "BODY_ENTERED"
    let goal ← Lean.Elab.Tactic.getMainGoal
    let expected ← Lean.instantiateMVars (← goal.getType)
    let eqArgs := expected.getAppArgs
    unless expected.isAppOfArity ``Eq 3 do
      throwError "Original incoming core read goal is not an equality"
    let lhs := eqArgs[1]!.consumeMData
    let rhs := eqArgs[2]!.consumeMData
    let lhsArgs := lhs.getAppArgs
    let lhsHead := lhs.getAppFn.consumeMData
    let (originalCore, chart, point) ←
      match lhsHead with
      | .const name _ =>
        unless name == ``Subtype.val && lhsArgs.size == 5 do
          throwError "Original incoming core read changed its subtype projection layout: {name}, {lhsArgs.size} arguments"
        pure (lhsArgs[2]!, lhsArgs[3]!, lhsArgs[4]!)
      | .proj name index value =>
        unless name == ``Subtype && index == 0 && lhsArgs.size == 2 do
          throwError "Original incoming core read changed its literal projection"
        pure (value, lhsArgs[0]!, lhsArgs[1]!)
      | _ => throwError "Original incoming core read has an unexpected projection head"
    let checkTypeLayout (info : Lean.ConstantInfo) (expectedCount : Nat) : Lean.Elab.Tactic.TacticM Unit := do
      let mut type := info.type.consumeMData
      let mut count := 0
      let mut scanning := true
      while scanning do
        match type with
        | .forallE _ _ body _ =>
          count := count + 1
          type := body.consumeMData
        | .letE .. => throwError "Stored original supplier unexpectedly has a type-level let: {info.name}"
        | _ => scanning := false
      unless count == expectedCount && info.levelParams.length == 1 do
        throwError "Stored original supplier arity or own universes changed: {info.name}, {count}, {info.levelParams}"
    let unfoldExact (expression : Lean.Expr) (name : Lean.Name) (arity : Nat) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let expression := expression.consumeMData
      let .const actual levels := expression.getAppFn.consumeMData
        | throwError "Stored original incoming wrapper has no constant head"
      let args := expression.getAppArgs
      unless actual == name && args.size == arity do
        throwError "Stored original incoming wrapper name or arity changed: {actual}, {args.size}"
      let info ← Lean.getConstInfo name
      checkTypeLayout info arity
      let .defnInfo definition := info
        | throwError "Stored original incoming wrapper is no longer an ordinary definition"
      unless levels.length == definition.levelParams.length do
        throwError "Stored original incoming wrapper occurrence universes changed"
      unless !definition.value.hasFVar && !definition.value.hasMVar &&
          !definition.value.hasLevelMVar && !definition.value.hasLooseBVars do
        throwError "Stored original incoming wrapper body is not closed"
      let mut body := definition.value.consumeMData
      let mut lambdaCount := 0
      let mut scanning := true
      while scanning do
        match body with
        | .lam _ _ tail _ =>
          lambdaCount := lambdaCount + 1
          body := tail.consumeMData
        | .letE .. => throwError "Stored original incoming wrapper unexpectedly has a body-level let"
        | _ => scanning := false
      unless lambdaCount == arity do
        throwError "Stored original incoming wrapper lambda count changed"
      let instantiated := definition.value.instantiateLevelParams definition.levelParams levels
      pure ((Lean.mkAppN instantiated args).headBeta.consumeMData)
    let inverseCore ← unfoldExact originalCore
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.core 15
    let constructor ← unfoldExact inverseCore
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCompactInverse.core 22
    let .const constructorName constructorLevels := constructor.getAppFn.consumeMData
      | throwError "Stored original incoming constructor has no constant head"
    let constructorArgs := constructor.getAppArgs
    unless constructorName == ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas.ofField &&
        constructorArgs.size == 18 do
      throwError "Stored original incoming constructor name or full arguments changed"
    let constructorInfo ← Lean.getConstInfo constructorName
    checkTypeLayout constructorInfo 18
    let readName := ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas.ofField_read
    let readInfo ← Lean.getConstInfo readName
    checkTypeLayout readInfo 20
    unless constructorLevels.length == readInfo.levelParams.length do
      throwError "Original field-read theorem occurrence universes changed"
    let originalPointwiseValue := (Lean.mkApp constructorArgs[11]! point).headBeta.consumeMData
    unless originalPointwiseValue == rhs do
      throwError "Original incoming field-read supplier changed the exact original right endpoint"
    observe "EXACT_TWO_WRAPPERS_AND_ORIGINAL_RIGHT_ENDPOINT_READ"
    let proof := Lean.mkAppN (Lean.mkConst readName constructorLevels)
      (constructorArgs ++ #[chart, point])
    if proof.hasMVar || proof.hasLevelMVar || proof.hasLooseBVars then
      throwError "Original incoming field-read term has unresolved or loose variables"
    observe "ORIGINAL_OF_FIELD_READ_TERM_READY"
    Lean.Elab.Tactic.closeMainGoal
      (Lean.Name.mkSimple "p043_incoming_original_of_field_read") proof
    observe "CHECKED_ORIGINAL_ASSIGNMENT_RETURNED"

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming
end
end SourceAssemblyPart10
end P043SourceLocalInverseAssemblyPart1
