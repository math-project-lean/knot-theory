import P043GlobalIncomingOriginalColumnEnergyPrefixAssembly
import P043GlobalOriginalCylinderOutgoingTargetReadbacks
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043GlobalIncomingCylinderReadbackPrefix

set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalIncomingOriginalEnergy. -/
section P043GlobalOriginalForwardEnergyAssemblyPart6

/-! The incoming original g-column energy bound holds on the complete
native cylinder, including its axis. The regular calculation is extended
by the original dense known set and continuity of both physical energies. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalEnergy
open Geometry.GG41Original (IncomingCylinder)
open P039FlatSignedSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (delta mu : ℝ)
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "O" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor w.B delta mu
local notation "rho" => P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B

p043_incoming_column_observe "cp620_forward_005_clampedPoint"
def clampedPoint (p : IncomingCylinder) : Completion.Ambient d.disk :=
  P043OriginalPhysicalEndEnergy.physicalEndPoint S false
    (incomingNativeSphereMap n p.1,⟨max 1 p.2,lt_of_lt_of_le (show (0 : ℝ)<1 by norm_num) (le_max_left (1 : ℝ) p.2)⟩)

p043_incoming_column_observe "cp620_forward_006_clampedPoint_continuous"
theorem clampedPoint_continuous : Continuous (clampedPoint x d n S) := by
  apply (P043OriginalPhysicalEndEnergy.physicalEndPoint_continuous S false).comp
  exact ((incomingNativeSphereMap n).continuous.comp continuous_fst).prodMk
    ((continuous_const.max continuous_snd).subtype_mk _)

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
local notation "c" => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R s
local notation "E" => (fun m : ℕ => P043GlobalOrderedChannelEnergy.energy O r m c)

p043_incoming_column_observe "cp620_forward_007_energy_zero_low"
theorem energy_zero_low (m : ℕ) (p : IncomingCylinder) (hp : p.2<2) : E m p=0 := by
  have hcover := (A).covers p
  let i := Classical.choose hcover
  let z := Classical.choose (Classical.choose_spec hcover)
  have hz := (Classical.choose_spec (Classical.choose_spec hcover)).1
  have he := (Classical.choose_spec (Classical.choose_spec hcover)).2
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let options ← Lean.getOptions
      if Lean.debug.skipKernelTC.get options || Lean.Elab.async.get options then
        throwError "P043 original Forward007 requires ordinary synchronous kernel checking"
      let record (stage : String) (fields : List (String × Lean.Json)) :
          Lean.Elab.Tactic.TacticM Unit := do
        let state ← getThe Lean.Core.State
        let errors := state.messages.toList.foldl
          (fun (count : Nat) message => if message.severity == .error then count + 1 else count) 0
        unless errors == 0 do
          throwError "P043 original Forward007 refuses construction after an earlier error"
      let unresolved (expression : Lean.Expr) : Bool :=
        expression.hasMVar || expression.hasLevelMVar || expression.hasLooseBVars
      record "ORIGINAL_GOAL_SELECTION_ENTERED" []
      let goal ← Lean.Elab.Tactic.getMainGoal
      let originalGoal ← Lean.instantiateMVars (← goal.getType)
      let goalArguments := originalGoal.consumeMData.getAppArgs
      unless originalGoal.consumeMData.getAppFn.isConstOf ``Eq &&
          goalArguments.size == 3 && goalArguments[0]!.consumeMData.isConstOf ``Real &&
          !unresolved originalGoal do
        throwError "P043 original Forward007 lost its exact original real equality goal"
      let energyName : Lean.Name :=
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOrderedChannelEnergy.energy
      let readName : Lean.Name :=
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOrderedChannelEnergy.energy_read
      let originalLeft := goalArguments[1]!.consumeMData.headBeta.consumeMData
      let .const actualEnergyName energyLevels := originalLeft.getAppFn
        | throwError "P043 original Forward007 lost the original energy application"
      let originalArguments := originalLeft.getAppArgs
      unless actualEnergyName == energyName && energyLevels.length == 2 &&
          originalArguments.size == 5 do
        throwError "P043 original Forward007 changed its fixed energy head or original five arguments"
      let originalRank ← Lean.Meta.getLocalDeclFromUserName `r
      let originalOrder ← Lean.Meta.getLocalDeclFromUserName `m
      let originalPoint ← Lean.Meta.getLocalDeclFromUserName `p
      unless Lean.Expr.equal originalArguments[1]! (Lean.mkFVar originalRank.fvarId) &&
          Lean.Expr.equal originalArguments[2]! (Lean.mkFVar originalOrder.fvarId) &&
          Lean.Expr.equal originalArguments[4]! (Lean.mkFVar originalPoint.fvarId) do
        throwError "P043 original Forward007 changed its original rank, derivative order or point"
      let selectedArguments := originalArguments.extract 0 4
      unless selectedArguments[0]!.consumeMData.getAppFn.isConstOf
          ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CylinderChannels.Incoming.channel &&
          selectedArguments[0]!.consumeMData.getAppArgs.size == 12 &&
          selectedArguments[3]!.consumeMData.getAppFn.isConstOf
          ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderCore.core &&
          selectedArguments[3]!.consumeMData.getAppArgs.size == 15 do
        throwError "P043 original Forward007 lost its original channel or original constructed core"
      record "ORIGINAL_FOUR_GOAL_ARGUMENTS_SELECTED" [
        ("original_goal_expr_hash", Lean.toJson (toString originalGoal.hash)),
        ("selected_channel_expr_hash", Lean.toJson (toString selectedArguments[0]!.hash)),
        ("selected_original_core_expr_hash", Lean.toJson (toString selectedArguments[3]!.hash)),
        ("no_channel_core_or_paired_projection_reelaborated", Lean.toJson true)]
      let originalIndex ← Lean.Meta.getLocalDeclFromUserName `i
      let originalCoordinate ← Lean.Meta.getLocalDeclFromUserName `z
      let originalMembership ← Lean.Meta.getLocalDeclFromUserName `hz
      let indexExpression := Lean.mkFVar originalIndex.fvarId
      let coordinateExpression := Lean.mkFVar originalCoordinate.fvarId
      let membershipExpression := Lean.mkFVar originalMembership.fvarId
      let readArguments := selectedArguments ++ #[indexExpression, coordinateExpression, membershipExpression]
      let energyInfo ← Lean.getConstInfo energyName
      let readInfo ← Lean.getConstInfo readName
      let .defnInfo energyData := energyInfo
        | throwError "P043 original Forward007 fixed energy is no longer its qualified definition"
      let .safe := energyData.safety
        | throwError "P043 original Forward007 fixed energy must remain safe"
      let .thmInfo _ := readInfo
        | throwError "P043 original Forward007 fixed readback is no longer its qualified theorem"
      unless energyInfo.levelParams == [`u, `v] && readInfo.levelParams == energyInfo.levelParams do
        throwError "P043 original Forward007 fixed energy/readback universe binders changed"
      let readNames : Array Lean.Name := #[`D, `r, `m, `s, `i, `z, `hz]
      let mut readType := readInfo.type.instantiateLevelParams readInfo.levelParams energyLevels
      let mut energyType := energyInfo.type.instantiateLevelParams energyInfo.levelParams energyLevels
      for index in [:7] do
        let .forallE name domain body kind := readType.consumeMData
          | throwError m!"P043 original Forward007 fixed readback lost binder {index}"
        unless name == readNames[index]! && kind == .default do
          throwError m!"P043 original Forward007 fixed readback changed binder {index}"
        if index < 4 then
          let .forallE energyBinder energyDomain energyBody energyKind := energyType.consumeMData
            | throwError m!"P043 original Forward007 fixed energy lost binder {index}"
          unless energyBinder == name && energyKind == kind && Lean.Expr.equal energyDomain domain do
            throwError m!"P043 original Forward007 fixed energy/readback domain changed at {index}"
          energyType := energyBody.instantiate1 readArguments[index]!
        readType := body.instantiate1 readArguments[index]!
      let readProof := Lean.mkAppN (Lean.Expr.const readName energyLevels) readArguments
      let inferredReadType ← Lean.instantiateMVars (← Lean.Meta.inferType readProof)
      unless Lean.Expr.equal inferredReadType readType && !unresolved readProof && !unresolved readType do
        throwError "P043 original Forward007 fixed readback differs from its complete stored substitution"
      let readEquality := readType.consumeMData.getAppArgs
      unless readType.consumeMData.getAppFn.isConstOf ``Eq && readEquality.size == 3 &&
          readEquality[0]!.consumeMData.isConstOf ``Real do
        throwError "P043 original Forward007 fixed readback lost its original real equality"
      let readLeft := readEquality[1]!.consumeMData
      let readLeftArguments := readLeft.getAppArgs
      unless Lean.Expr.equal readLeft.getAppFn originalLeft.getAppFn &&
          readLeftArguments.size == 5 do
        throwError "P043 original Forward007 fixed readback lost the selected original energy"
      for index in [:4] do
        unless Lean.Expr.equal readLeftArguments[index]! selectedArguments[index]! do
          throwError m!"P043 original Forward007 fixed readback changed selected argument {index}"
      let readPoint := readLeftArguments[4]!.consumeMData
      let pointArguments := readPoint.getAppArgs
      unless readPoint.getAppFn.isConstOf
          ``KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeAtlasData.projection &&
          pointArguments.size == 5 && Lean.Expr.equal pointArguments[3]! indexExpression &&
          Lean.Expr.equal pointArguments[4]! coordinateExpression do
        throwError "P043 original Forward007 fixed readback changed its original cover index or coordinate"
      record "FIXED_ORIGINAL_READBACK_TERM_CONSTRUCTED" [
        ("fixed_readback_complete_type_expr_hash", Lean.toJson (toString readType.hash)),
        ("term_inference_and_supplied_note_type_are_not_proof_acceptance", Lean.toJson true)]
      let (_, nextGoal) ← goal.note `hread readProof (some readType)
      Lean.Elab.Tactic.replaceMainGoal [nextGoal]
      record "ORDINARY_LOCAL_HREAD_NOTE_RETURNED" []

  have hpoint := congrArg (E m) he
  have hheight : ((C i).symm z).2 = p.2 :=
    congrArg (fun q : IncomingCylinder => q.2) he
  have hlowHeight : ((C i).symm z).2 < 2 := lt_of_eq_of_lt hheight hp
  have hlow := P043GlobalIncomingOriginalColumnEnergy.low_energy x d n S hS hAb anchor hR tau hn w R s m i z hz
    hlowHeight
  have hchart := hread.trans hlow
  exact hpoint.symm.trans hchart

p043_incoming_column_observe "cp620_forward_008_point_bound"
theorem point_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : IncomingCylinder) :
    E m p≤(multiplierBudget 4 r m B)^2*
      P043OriginalEnergyReadback.energy S hS R m s (clampedPoint x d n S p) := by
  have hleft := P043GlobalOrderedChannelEnergy.energy_continuous O r m c
  have hright : Continuous (fun q : IncomingCylinder =>
      (multiplierBudget 4 r m B)^2 *
        P043OriginalEnergyReadback.energy S hS R m s (clampedPoint x d n S q)) :=
    continuous_const.mul
      ((P043OriginalEnergyReadback.energy_spec S hS R m s).1.comp
        (clampedPoint_continuous x d n S))
  apply ContinuousWithinAt.closure_le
    (P043OriginalIncomingCylinderLocal.known_dense x d n S hS anchor hn w p)
    hleft.continuousAt.continuousWithinAt hright.continuousAt.continuousWithinAt
  intro q hq
  by_cases hlo : q.2<2
  · have hzero := energy_zero_low x d n S hS hAb anchor hR tau hn w delta mu R s m q hlo
    have hnonneg := mul_nonneg (sq_nonneg (multiplierBudget 4 r m B))
      (P043OriginalEnergyReadback.energy_nonneg S hS R m s (clampedPoint x d n S q))
    exact le_of_eq_of_le hzero hnonneg
  have hreg : incomingNativeSphereMap n q.1∉range KnotHolonomy.Unknotting.KnotType.unknotRepresentative :=
    hq.resolve_left hlo
  have hqa : q∈active := ⟨fun h=>hreg ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n q.1).mpr h),by
    change 0 < q.2
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_of_not_gt hlo)⟩
  have hcover := (A).covers q
  let i := Classical.choose hcover
  let z := Classical.choose (Classical.choose_spec hcover)
  have hz := (Classical.choose_spec (Classical.choose_spec hcover)).1
  have he := (Classical.choose_spec (Classical.choose_spec hcover)).2
  have h0 : (C i).symm z∈active :=
    Eq.mpr (congrArg (fun q : IncomingCylinder => q∈active) he) hqa
  have hz0 := chart_mem (C i) z hz h0
  have hzU : z∈P043GlobalIncomingRegularEnergy.domain i z h0 := by
    refine ⟨hz0,?_⟩
    change 1 < (chart (C i) z h0 z).val.2
    have hchartPoint := (chart_read (C i) z h0 z hz0).trans he
    have hheight := congrArg (fun q : IncomingCylinder => q.2) hchartPoint
    exact lt_of_lt_of_eq
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_of_not_gt hlo)) hheight.symm
  have h := P043GlobalIncomingOriginalColumnEnergy.regular_bound
    x d n S hS hAb anchor hR tau hn w R s i z h0 m B hB hb z hzU
  have hP : (physicalPoint x d n S (C i) z h0 z).val=clampedPoint x d n S q := by
    have hchartPoint := (chart_read (C i) z h0 z hz0).trans he
    have ht : 1≤q.2 := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hlo)
    simp only [physicalPoint,point,P037OriginalProduct.incomingSourcePoint,parameter,clampedPoint,
      P043OriginalPhysicalEndEnergy.physicalEndPoint,hchartPoint,max_eq_right ht]
    rfl
  have houtput := congrArg (fun p : Completion.Ambient d.disk =>
    (multiplierBudget 4 r m B)^2 * P043OriginalEnergyReadback.energy S hS R m s p) hP
  have hbound := le_of_le_of_eq h houtput
  have hread := P043GlobalOrderedChannelEnergy.energy_read O r m c i z hz
  have hpoint := congrArg (E m) he
  have hinput := hpoint.symm.trans hread
  exact le_of_eq_of_le hinput hbound

#print axioms point_bound
#print axioms energy_zero_low
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalEnergy

end
end P043GlobalOriginalForwardEnergyAssemblyPart6

