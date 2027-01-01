import P043OriginalIncomingPhysicalForward
import P043OriginalIncomingCylinderTarget
import P043CoreCapCylinderRefinementTargetMonoid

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalForward
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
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

def targetLinear
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (delta mu : ℝ) : (OriginalCore S 0 R0×KnotHolonomy.P036OriginalNativeHodgeData.SelfDualCore S hS Ra)→ₗ[ℝ]
      (channel delta mu).TargetCore := by
  have hDescent := P043CoreCapCylinderRefinementTargetMonoid.descendLinear x d S hS hAb anchor D26 J C cv F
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
    (P043OriginalIncomingCylinderTarget.target_two_signed x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26)
  dsimp (config := { instances := true }) only [P043IncomingCylinderChannel.channel,
    P043LocalPhysicalChannel.channel,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.TargetCore,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.topology,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.colourNormed,
    P036OriginalTargetDensity.OriginalNativeAnalyticChannel.colourInner,
    P043IncomingCylinderAtlas.charts] at hDescent ⊢
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let describe (e : Lean.Expr) : String :=
        let e := e.consumeMData
        let headName := match e.getAppFn with
          | .const name _ => name.toString
          | .fvar id => s!"<fvar:{id.name}>"
          | .mvar id => s!"<mvar:{id.name}>"
          | .sort _ => "<sort>"
          | .forallE _ _ _ _ => "<forall>"
          | .lam _ _ _ _ => "<lambda>"
          | .letE _ _ _ _ _ => "<let>"
          | .proj name index _ => s!"<projection:{name}:{index}>"
          | _ => "<other>"
        s!"head={headName}; appArgs={e.getAppNumArgs}; hash64={e.hash}; hasExprMVar={e.hasExprMVar}"
      pure ()
      let goal ← Lean.Elab.Tactic.getMainGoal
      let target ← Lean.instantiateMVars (← goal.getType)
      let supplier ← Lean.Meta.getLocalDeclFromUserName `hDescent
      let supplierType ← Lean.instantiateMVars supplier.type
      let target := target.consumeMData
      let supplierType := supplierType.consumeMData
      let args := target.getAppArgs
      let supplierArgs := supplierType.getAppArgs
      let mut report := "DIAGNOSTIC_ONLY before the additional original coverData delta. Seven direct argument comparisons only; hash64 is not SHA256; syntactic inequality is not definitional inequality or proof failure. No normalization, inferred types, TC search, or isDefEq is requested by this diagnostic.\n"
      if target.getAppFn.isConstOf ``LinearMap && args.size == 11 &&
          supplierType.getAppFn.isConstOf ``LinearMap && supplierArgs.size == 11 then
        let leftTarget := (args[6]!).consumeMData
        let rightTarget := (supplierArgs[6]!).consumeMData
        let leftTargetArgs := leftTarget.getAppArgs
        let rightTargetArgs := rightTarget.getAppArgs
        if leftTarget.getAppFn.isConstOf ``ActualNativeCores.Target && leftTargetArgs.size == 10 &&
            rightTarget.getAppFn.isConstOf ``ActualNativeCores.Target && rightTargetArgs.size == 10 then
          let leftAtlas := (leftTargetArgs[2]!).consumeMData
          let rightAtlas := (rightTargetArgs[2]!).consumeMData
          let leftAtlasArgs := leftAtlas.getAppArgs
          let rightAtlasArgs := rightAtlas.getAppArgs
          if leftAtlas.getAppFn.isConstOf ``P043LocalQuotientAtlas.atlas && leftAtlasArgs.size == 18 &&
              rightAtlas.getAppFn.isConstOf ``P043LocalQuotientAtlas.atlas && rightAtlasArgs.size == 18 then
            let leftCover := (leftAtlasArgs[17]!).consumeMData
            let rightCover := (rightAtlasArgs[17]!).consumeMData
            let leftChildren := leftCover.getAppArgs
            let rightChildren := rightCover.getAppArgs
            report := report ++ s!"coverData.goal={describe leftCover}\ncoverData.hDescent={describe rightCover}\n"
            if leftCover.getAppFn.isConstOf ``P043IncomingCylinderAtlas.coverData && leftChildren.size == 7 &&
                rightCover.getAppFn.isConstOf ``P043IncomingCylinderAtlas.coverData && rightChildren.size == 7 then
              let labels : Array String := #["order_n", "neZero_n", "spectral_x", "working_disk_d",
                "gamma", "hgamma_positive", "hwidth_bound"]
              for i in [:7] do
                let label := labels[i]!
                let left := leftChildren[i]!
                let right := rightChildren[i]!
                report := report ++ s!"coverData[{i}:{label}].goal={describe left}\n"
                report := report ++ s!"coverData[{i}:{label}].hDescent={describe right}\n"
                report := report ++ s!"coverData[{i}:{label}].syntactic_eq={left == right}\n"
                -- Diagnostic only: at most two proof applications, seven
                -- direct children each, and four stored head levels per side.
                if i == 5 || i == 6 then
                  let leftProof := left.consumeMData
                  let rightProof := right.consumeMData
                  let leftHead := leftProof.getAppFn
                  let rightHead := rightProof.getAppFn
                  report := report ++ s!"coverProof[{i}:{label}].goal_head={describe leftHead}; hasLevelMVar={leftHead.hasLevelMVar}\n"
                  report := report ++ s!"coverProof[{i}:{label}].hDescent_head={describe rightHead}; hasLevelMVar={rightHead.hasLevelMVar}\n"
                  report := report ++ s!"coverProof[{i}:{label}].head_syntactic_eq={leftHead == rightHead}\n"
                  report := report ++ s!"coverProof[{i}:{label}].root_mdata_stripped_syntactic_eq={leftProof == rightProof}\n"
                  for side in [:2] do
                    let sideName := if side == 0 then "goal" else "hDescent"
                    let proofHead := if side == 0 then leftHead else rightHead
                    match proofHead with
                    | .const name levels =>
                      report := report ++ s!"coverProof[{i}:{label}].{sideName}_constant={name}; level_count={levels.length}; level_limit=4\n"
                      let mut levelIndex := 0
                      for level in levels.take 4 do
                        report := report ++ s!"coverProof[{i}:{label}].{sideName}_level[{levelIndex}]={level}; hasMVar={level.hasMVar}; hasParam={level.hasParam}\n"
                        levelIndex := levelIndex + 1
                    | _ =>
                      report := report ++ s!"coverProof[{i}:{label}].{sideName}_head_not_constant; level comparison skipped\n"
                  let leftProofChildren := leftProof.getAppArgs
                  let rightProofChildren := rightProof.getAppArgs
                  let expectedProofName : Lean.Name := if i == 5 then
                    ``GG41OriginalSelection.gamma_pos else
                    ``P043IncomingCylinderChannel.weight._proof_2
                  report := report ++ s!"coverProof[{i}:{label}].goal_children={leftProofChildren.size}; hDescent_children={rightProofChildren.size}; child_limit=7\n"
                  if leftHead.isConstOf expectedProofName && rightHead.isConstOf expectedProofName &&
                      leftProofChildren.size == 7 && rightProofChildren.size == 7 then
                    let proofLabels : Array String := if i == 5 then
                      #["spectral_x", "working_disk_d", "order_n", "setup_S", "order_positive_hn", "anchor", "original_selection_B"] else
                      #["spectral_x", "working_disk_d", "order_n", "order_positive_hn", "setup_S", "anchor", "original_selection_B"]
                    for j in [:7] do
                      let childLabel := proofLabels[j]!
                      let leftChild := leftProofChildren[j]!
                      let rightChild := rightProofChildren[j]!
                      report := report ++ s!"coverProof[{i}:{label}].child[{j}:{childLabel}].goal={describe leftChild}; hasLevelMVar={leftChild.hasLevelMVar}\n"
                      report := report ++ s!"coverProof[{i}:{label}].child[{j}:{childLabel}].hDescent={describe rightChild}; hasLevelMVar={rightChild.hasLevelMVar}\n"
                      report := report ++ s!"coverProof[{i}:{label}].child[{j}:{childLabel}].syntactic_eq={leftChild == rightChild}\n"
                      report := report ++ s!"coverProof[{i}:{label}].child[{j}:{childLabel}].root_mdata_stripped_syntactic_eq={leftChild.consumeMData == rightChild.consumeMData}\n"
                  else
                    report := report ++ s!"coverProof[{i}:{label}].expected original proof constant with seven arguments on both sides; child comparison skipped\n"
            else
              report := report ++ "Expected original seven-argument coverData applications; comparison skipped.\n"
          else
            report := report ++ "Expected eighteen-argument target atlases; comparison skipped.\n"
        else
          report := report ++ "Expected ten-argument original Target applications; comparison skipped.\n"
      else
        report := report ++ "Expected eleven-argument LinearMap types; comparison skipped.\n"
      pure ()
  dsimp (config := { instances := true }) only [P043IncomingCylinderAtlas.coverData] at hDescent ⊢
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let mark : String → Lean.Elab.Tactic.TacticM Unit := fun suffix => do
        pure ()
      let describe (e : Lean.Expr) : String :=
        let e := e.consumeMData
        let headName := match e.getAppFn with
          | .const name _ => name.toString
          | .fvar id => s!"<fvar:{id.name}>"
          | .mvar id => s!"<mvar:{id.name}>"
          | .sort _ => "<sort>"
          | .forallE _ _ _ _ => "<forall>"
          | .lam _ _ _ _ => "<lambda>"
          | .letE _ _ _ _ _ => "<let>"
          | .proj name index _ => s!"<projection:{name}:{index}>"
          | _ => "<other>"
        s!"head={headName}; appArgs={e.getAppNumArgs}; hash64={e.hash}; hasExprMVar={e.hasExprMVar}"
      mark "entered"
      let goal ← Lean.Elab.Tactic.getMainGoal
      let rawTarget ← goal.getType
      let supplier ← Lean.Meta.getLocalDeclFromUserName `hDescent
      let rawSupplierType := supplier.type
      let mut report := "DIAGNOSTIC_ONLY; actual current goal and local hDescent type. hash64 is not SHA256. Syntactic equality is not definitional equality or a proof-acceptance test. No normalization, TC search, or isDefEq is requested by this diagnostic.\n"
      report := report ++ s!"goal.raw={describe rawTarget}\nhDescent.raw={describe rawSupplierType}\n"
      pure ()
      mark "before_instantiate"
      let target ← Lean.instantiateMVars rawTarget
      let supplierType ← Lean.instantiateMVars rawSupplierType
      let target := target.consumeMData
      let supplierType := supplierType.consumeMData
      let args := target.getAppArgs
      let supplierArgs := supplierType.getAppArgs
      report := report ++ s!"goal.instantiated={describe target}\nhDescent.instantiated={describe supplierType}\n"
      if target.getAppFn.isConstOf ``LinearMap && args.size == 11 &&
          supplierType.getAppFn.isConstOf ``LinearMap && supplierArgs.size == 11 then
        let labels : Array String := #["scalar_R", "scalar_S", "semiring_R", "semiring_S",
          "scalar_hom", "source_carrier", "target_carrier", "source_AddCommMonoid",
          "target_AddCommMonoid", "source_Module", "target_Module"]
        for i in [:11] do
          let label := labels[i]!
          let left := args[i]!
          let right := supplierArgs[i]!
          report := report ++ s!"parameter[{i}:{label}].goal={describe left}\n"
          report := report ++ s!"parameter[{i}:{label}].hDescent={describe right}\n"
          report := report ++ s!"parameter[{i}:{label}].syntactic_eq={left == right}\n"
        -- Only one application level, at most 12 children of each of the four
        -- algebra dictionary parameters. No recursive rendering/traversal.
        for i in [7:11] do
          let leftArgs := (args[i]!).consumeMData.getAppArgs
          let rightArgs := (supplierArgs[i]!).consumeMData.getAppArgs
          report := report ++ s!"dictionary[{i}].goal_children={leftArgs.size}; hDescent_children={rightArgs.size}; child_limit=12\n"
          for j in [:min leftArgs.size 12] do
            report := report ++ s!"dictionary[{i}].goal_child[{j}]={describe leftArgs[j]!}\n"
          for j in [:min rightArgs.size 12] do
            report := report ++ s!"dictionary[{i}].hDescent_child[{j}]={describe rightArgs[j]!}\n"
          for j in [:min (min leftArgs.size rightArgs.size) 12] do
            report := report ++ s!"dictionary[{i}].child[{j}].syntactic_eq={leftArgs[j]! == rightArgs[j]!}\n"
        -- Diagnostic-only target decomposition: ten direct Target arguments,
        -- then one level below six selected target component carrier/instances.
        -- No normalization, inferred types, TC search, or definitional equality.
        mark "target_children_entered"
        let targetCarrier := (args[6]!).consumeMData
        let supplierTargetCarrier := (supplierArgs[6]!).consumeMData
        let targetChildren := targetCarrier.getAppArgs
        let supplierTargetChildren := supplierTargetCarrier.getAppArgs
        report := report ++ s!"targetCarrier.goal_children={targetChildren.size}; hDescent_children={supplierTargetChildren.size}; child_limit=10\n"
        if targetCarrier.getAppFn.isConstOf ``ActualNativeCores.Target &&
            supplierTargetCarrier.getAppFn.isConstOf ``ActualNativeCores.Target &&
            targetChildren.size == 10 && supplierTargetChildren.size == 10 then
          let targetLabels : Array String := #["base_M", "base_topology", "atlas_A", "colour_V",
            "colour_NormedAddCommGroup", "colour_InnerProductSpace", "adjoint_B",
            "alternating_R", "hodge_H", "scalar_R0"]
          for j in [:10] do
            let label := targetLabels[j]!
            let left := targetChildren[j]!
            let right := supplierTargetChildren[j]!
            report := report ++ s!"targetCarrier[{j}:{label}].goal={describe left}\n"
            report := report ++ s!"targetCarrier[{j}:{label}].hDescent={describe right}\n"
            report := report ++ s!"targetCarrier[{j}:{label}].syntactic_eq={left == right}\n"
          -- One bounded level below the actual target atlas. The labels are
          -- the eighteen stored binders of P043LocalQuotientAtlas.atlas.
          let leftAtlas := (targetChildren[2]!).consumeMData
          let rightAtlas := (supplierTargetChildren[2]!).consumeMData
          let leftAtlasChildren := leftAtlas.getAppArgs
          let rightAtlasChildren := rightAtlas.getAppArgs
          report := report ++ s!"targetAtlas.goal_children={leftAtlasChildren.size}; hDescent_children={rightAtlasChildren.size}; child_limit=18\n"
          if leftAtlas.getAppFn.isConstOf ``P043LocalQuotientAtlas.atlas &&
              rightAtlas.getAppFn.isConstOf ``P043LocalQuotientAtlas.atlas &&
              leftAtlasChildren.size == 18 && rightAtlasChildren.size == 18 then
            let atlasLabels : Array String := #["cover_base_M", "cover_topology_M", "cover_T2Space_M",
              "model_E", "model_NormedAddCommGroup_E", "model_NormedSpace_E", "model_H",
              "model_topology_H", "chartedSpace", "modelWithCorners_I", "dimension_m",
              "order_n", "chart_index", "charts_C", "base_action", "quotient_X",
              "quotient_topology_X", "coverData_D"]
            for k in [:18] do
              let label := atlasLabels[k]!
              let left := leftAtlasChildren[k]!
              let right := rightAtlasChildren[k]!
              report := report ++ s!"targetAtlas[{k}:{label}].goal={describe left}\n"
              report := report ++ s!"targetAtlas[{k}:{label}].hDescent={describe right}\n"
              report := report ++ s!"targetAtlas[{k}:{label}].syntactic_eq={left == right}\n"
          else
            report := report ++ "Expected both target atlases to have the eighteen original atlas arguments; labelled atlas comparison skipped.\n"
        else
          report := report ++ "Expected both target carriers to be ActualNativeCores.Target with ten arguments; labelled target comparison skipped.\n"
        -- Prod AddCommMonoid children 0/1 are component carriers, 2/3 their
        -- Submodule instances. Prod Module children 6/7 are component Modules.
        let targetSelections : Array (Nat × Nat) := #[(8, 0), (8, 1), (8, 2), (8, 3), (10, 6), (10, 7)]
        for selection in targetSelections do
          let i := selection.1
          let j := selection.2
          let leftDictionary := (args[i]!).consumeMData.getAppArgs
          let rightDictionary := (supplierArgs[i]!).consumeMData.getAppArgs
          if j < leftDictionary.size && j < rightDictionary.size then
            let leftChildren := (leftDictionary[j]!).consumeMData.getAppArgs
            let rightChildren := (rightDictionary[j]!).consumeMData.getAppArgs
            report := report ++ s!"targetComponent[{i}:{j}].goal_children={leftChildren.size}; hDescent_children={rightChildren.size}; child_limit=12\n"
            for k in [:min leftChildren.size 12] do
              report := report ++ s!"targetComponent[{i}:{j}].goal_child[{k}]={describe leftChildren[k]!}\n"
            for k in [:min rightChildren.size 12] do
              report := report ++ s!"targetComponent[{i}:{j}].hDescent_child[{k}]={describe rightChildren[k]!}\n"
            for k in [:min (min leftChildren.size rightChildren.size) 12] do
              report := report ++ s!"targetComponent[{i}:{j}].child[{k}].syntactic_eq={leftChildren[k]! == rightChildren[k]!}\n"
          else
            report := report ++ s!"targetComponent[{i}:{j}].missing_component; comparison skipped\n"
        mark "target_children_returned"
      else
        report := report ++ "Expected outer LinearMap with 11 arguments on both sides; no pair comparison performed. Existing proof construction still follows.\n"
      pure ()
      mark "returned"
  exact hDescent

#print axioms targetLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalForward
