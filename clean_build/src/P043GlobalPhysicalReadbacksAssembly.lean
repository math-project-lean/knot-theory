import P043OriginalIncomingPhysicalForward
import P043RotationCylinderRefinementEnergy
import P043PhysicalGlobalFrameBase
import P043OriginalCollarSliceMeasure
import P043OriginalTargetEndEnergy
import P043CoreCapCylinderRefinementTarget

set_option linter.unusedSectionVars false


/-! Guarded compact projections of the exact original paired witness for physical readbacks.
The ordinary comparison getter is reconstructed from the resolved original
witness type, so it has exactly the same universes, eight parameters and self.
No field-notation inference, assignments, new axioms, or kernel changes occur. -/
namespace P043PhysicalReadbacksProjectionSupport
open Lean Meta Elab Term

private def projectionPhase (label : String) : TermElabM Unit := do
  pure ()

private def guardedProjection (structureName projectionName : Name) (index : Nat)
    (value : Expr) : TermElabM Expr := do
  projectionPhase "PROJECTION:GUARD_ENTER"
  let value ← instantiateMVars value
  let valueType ← instantiateMVars (← whnf (← inferType value))
  projectionPhase "PROJECTION:WITNESS_TYPE_RESOLVED"
  let witnessFlags := Json.mkObj [
    ("value_has_mvars", toJson value.hasMVar),
    ("value_type_has_mvars", toJson valueType.hasMVar)]
  pure ()
  unless !value.hasMVar && !valueType.hasMVar do
    throwError "Original projection witness unresolved: value={value.hasMVar}, type={valueType.hasMVar}"
  let .const actualStructure levels := valueType.getAppFn
    | throwError "Original witness type has no constant structure head"
  unless actualStructure == structureName && valueType.getAppNumArgs == 8 do
    throwError "Original witness is not the exact eight-parameter PairedShape"
  let env ← getEnv
  let some info := env.getProjectionFnInfo? projectionName
    | throwError "Missing original projection metadata: {projectionName}"
  unless info.ctorName == structureName ++ `mk && info.numParams == 8 &&
      info.i == index && !info.fromClass do
    throwError "Unexpected original projection metadata: {projectionName}"
  let .ctorInfo ctor ← getConstInfo info.ctorName
    | throwError "Original projection constructor is not a constructor"
  unless ctor.induct == structureName && ctor.cidx == 0 &&
      ctor.numParams == 8 && ctor.numFields == 8 do
    throwError "Unexpected original PairedShape constructor metadata"
  let structureInfo ← getConstInfo structureName
  let projectionInfo ← getConstInfo projectionName
  unless projectionInfo.levelParams == structureInfo.levelParams &&
      levels.length == structureInfo.levelParams.length do
    throwError "Original projection universe parameter order does not match its structure"
  projectionPhase "PROJECTION:METADATA_CHECKED"
  let ordinaryField := mkAppN (mkConst projectionName levels) (valueType.getAppArgs.push value)
  unless !ordinaryField.hasMVar do
    throwError "Reconstructed original field retains unresolved metavariables"
  let projected := Expr.proj structureName index value
  projectionPhase "PROJECTION:BEFORE_PRIMITIVE_TYPE_INFERENCE"
  let projectedType ← instantiateMVars (← inferType projected)
  projectionPhase "PROJECTION:PRIMITIVE_TYPE_INFERRED"
  let ordinaryType ← instantiateMVars (← inferType ordinaryField)
  unless !projectedType.hasMVar && !ordinaryType.hasMVar do
    throwError "Original projection inferred types retain unresolved metavariables"
  projectionPhase "PROJECTION:ORDINARY_TYPE_INFERRED"
  unless ← isDefEq projectedType ordinaryType do
    throwError "Primitive original projection has a different type"
  projectionPhase "PROJECTION:TYPES_DEFEQ"
  unless ← isDefEq projected ordinaryField do
    throwError "Primitive original projection differs from the ordinary original field"
  projectionPhase "PROJECTION:VALUES_DEFEQ"
  let record := Json.mkObj [
    ("kind", toJson "GUARDED_PRIMITIVE_PROJECTION_OF_SAME_ORIGINAL_WITNESS"),
    ("structure", toJson structureName.toString),
    ("projection", toJson projectionName.toString),
    ("field_index", toJson index),
    ("constructor", toJson ctor.name.toString),
    ("parameter_count", toJson ctor.numParams),
    ("field_count", toJson ctor.numFields),
    ("universe_parameters", toJson (structureInfo.levelParams.map Name.toString)),
    ("original_getter_universe_order_matches_structure", toJson true),
    ("ordinary_getter_uses_exact_witness_type_parameters_and_same_witness", toJson true),
    ("witness_is_free_variable", toJson value.isFVar),
    ("witness_field_and_inferred_types_have_no_metavariables", toJson true),
    ("inferred_type_definitionally_equal", toJson true),
    ("ordinary_original_field_definitionally_equal", toJson true),
    ("ordinary_kernel_check_still_required", toJson true)]
  pure ()
  logInfo record.compress
  return projected

elab "p043_physical_readbacks_B% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
    1 value

elab "p043_physical_readbacks_Q% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.Q
    0 value

end P043PhysicalReadbacksProjectionSupport

/-! Preserved helper: P043GlobalIncomingOriginalCoreReadback. -/
section P043GlobalPhysicalReadbacksAssemblyPart1

/-! Literal original-to-cylinder source core readback, independent of the global norm estimates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative P039FlatSignedSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "deckZero" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "orbitType" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
local notation "forward" => P043OriginalIncomingPhysicalForward.sourceLinear
  x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu

private theorem incoming_inverse_read_of_B
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (anchor : Circle) (hn : 0<n)
    (B : GG41OriginalSelection x d n S hn anchor)
    (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
    (s : (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 delta mu).SourceCore) :
    signedInclusion x d S hS hAb anchor D26 SphereTimeModel
      P043IncomingCylinderAtlas.oldCharts P043IncomingCylinderAtlas.oldCharts_cover
      (incomingCylinderFiniteDiffeomorph n)
      ((P043CoreCapCylinderPhysicalSource.Incoming.cylinderEquivalence
        x d n hn S hS hAb anchor B D26 delta mu).symm s)=
      P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26 s := by
  change signedInclusion x d S hS hAb anchor D26 SphereTimeModel
    P043IncomingCylinderAtlas.oldCharts P043IncomingCylinderAtlas.oldCharts_cover
    (incomingCylinderFiniteDiffeomorph n)
    (P043RotationRestrictedCore.liftSigned x d S hS hAb anchor D26 SphereTimeModel
      P043IncomingCylinderAtlas.oldCharts P043IncomingCylinderAtlas.oldCharts_cover
      (incomingCylinderFiniteDiffeomorph n)
      (P043PhysicalCylinderProjection.Incoming.action_zero n)
      (P043PhysicalCylinderProjection.Incoming.action_add n)
      (P043PhysicalCylinderProjection.Incoming.orbit_type n)
      (P043RotationLocalSignedCore.backward x d S hS hAb anchor D26 SphereTimeModel
        (P043IncomingCylinderAtlas.charts n) (incomingCylinderFiniteDiffeomorph n)
        (P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le) s))=_
  unfold P043RotationRestrictedCore.liftSigned
  rw [P043RotationRankOneCore.signed_read]
  let t := P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 SphereTimeModel
    (P043IncomingCylinderAtlas.charts n) (incomingCylinderFiniteDiffeomorph n)
    (P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le) (q := 1) s
  have hread := P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 SphereTimeModel
    (P043IncomingCylinderAtlas.charts n)
    (P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le).chart_cover
    (incomingCylinderFiniteDiffeomorph n) t.val t.property
  exact congrArg
    (P043RotationRestrictedCore.lift (q := 1) x d S hS hAb anchor SphereTimeModel
      P043IncomingCylinderAtlas.oldCharts P043IncomingCylinderAtlas.oldCharts_cover
      (incomingCylinderFiniteDiffeomorph n)
      (P043PhysicalCylinderProjection.Incoming.action_zero n)
      (P043PhysicalCylinderProjection.Incoming.action_add n)
      (P043PhysicalCylinderProjection.Incoming.orbit_type n)) hread

abbrev oldCore_read (s : OriginalCore S 1 R1) :=
  (incoming_inverse_read_of_B x d n S hS hAb anchor hn (p043_physical_readbacks_B% w) D26 delta mu (forward s)).symm.trans
    (P043OriginalIncomingPhysicalForward.source_lift_read
      x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s)

example (s : OriginalCore S 1 R1) :
    P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)
      (P043OriginalIncomingPhysicalForward.sourceLinear
        x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s)=
      P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R1 s :=
  by
    exact oldCore_read x d n S hS hAb pos anchor hR tau hn w D26 delta mu R1 s


#print axioms oldCore_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalBound

end
end P043GlobalPhysicalReadbacksAssemblyPart1

/-! Preserved helper: P043GlobalOriginalPointReadbacks. -/
section P043GlobalPhysicalReadbacksAssemblyPart2


/-! Literal original tensor, connection and metric through any genuine
smooth regular parameter. All tangent slots use the actual manifold
derivative, as forced by the inverse-chart identity. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointReadbacks
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.P002I02 P026Ordinary P026OrdinaryCurvature
open KnotHolonomy.P043OriginalRegularTensor
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (P : Model 4→Complement S.completion)
  (U : Set (Model 4)) (hU : IsOpen U) (hP : pointSmooth S P U)

theorem fixed_point (p : Complement S.completion) (z : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    originalRegularPoint S p (coordinates S P p z)=P z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  simpa [originalRegularPoint,coordinates,extChartAt] using (extChartAt (𝓡 4) p).left_inv hp

include hU hP in
theorem tangent_fixed_chart (p : Complement S.completion) (z v : Model 4)
    (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    originalPreferredChartTangentMap S p (coordinates S P p z)
      (fderiv ℝ (coordinates S P p) z v)=mfderiv (𝓡 4) (𝓡 4) P z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  change ContMDiffOn (𝓡 4) (𝓡 4) ∞ P U at hP
  let f := coordinates S P p
  have ht : f z∈(extChartAt (𝓡 4) p).target := (extChartAt (𝓡 4) p).map_source hp
  have hi : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) p).symm (f z) :=
    ((contMDiffOn_extChartAt_symm (I:=𝓡 4) (n:=∞) p).contMDiffAt
      ((isOpen_extChartAt_target (I:=𝓡 4) p).mem_nhds ht)).mdifferentiableAt (by simp)
  have hf := (coordinates_smooth S P U hU hP p z hz hp).contMDiffAt.mdifferentiableAt (by simp)
  have hc := (hP.contMDiffAt (hU.mem_nhds hz)).continuousAt
  have he : ((extChartAt (𝓡 4) p).symm ∘ f)=ᶠ[𝓝 z] P := by
    filter_upwards [hc.eventually ((isOpen_extChartAt_source (I:=𝓡 4) p).mem_nhds hp)] with y hy
    exact (extChartAt (𝓡 4) p).left_inv hy
  have hd := he.mfderiv_eq (I:=𝓘(ℝ,Model 4)) (I':=𝓡 4)
  rw [mfderiv_comp z hi hf,mfderiv_eq_fderiv] at hd
  simp only [tangentSpaceCast] at hd
  exact congrArg (fun L : Model 4→L[ℝ]Model 4=>L v) hd

include hU hP in
theorem tensor_readback {r : ℕ} (T : CovariantTensor S.bundle r)
    (p : Complement S.completion) (z : Model 4) (hz : z∈U) (v : Fin r→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    KnotHolonomy.P043PhysicalGlobalFrame.tensor S T p (coordinates S P p z)
      (fun j=>fderiv ℝ (coordinates S P p) z (v j))=value S T P z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  change (actualOriginalFrame S.bundle (originalRegularPoint S p (coordinates S P p z))).symm
      (T (originalRegularPoint S p (coordinates S P p z))
        (fun j=>originalPreferredChartTangentMap S p (coordinates S P p z)
          (fderiv ℝ (coordinates S P p) z (v j))))=_
  have hv : (fun j=>originalPreferredChartTangentMap S p (coordinates S P p z)
      (fderiv ℝ (coordinates S P p) z (v j)))=(fun j=>mfderiv (𝓡 4) (𝓡 4) P z (v j)) := by
    funext j
    exact tangent_fixed_chart S P U hU hP p z (v j) hz hp
  rw [hv,fixed_point S P p z hp]
  rfl

include hU hP in
theorem coefficient_read (p : Complement S.completion) (z v : Model 4)
    (hz : z∈U) (c : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) c=
      KnotHolonomy.P043PhysicalGlobalFrame.coefficient S p (coordinates S P p z)
        (fderiv ℝ (coordinates S P p) z v) c := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  change originalFrameConnection S.bundle (actualAmbientSection S.bundle)
      (actualAmbientSection_smooth S.bundle) S.adjoint S.reference S.nativeAdjoint
      (actualOriginalPoint S.bundle (P z)) (mfderiv (𝓡 4) (𝓡 4) P z v) c=
    originalFrameConnection S.bundle (actualAmbientSection S.bundle)
      (actualAmbientSection_smooth S.bundle) S.adjoint S.reference S.nativeAdjoint
      (actualOriginalPoint S.bundle (originalRegularPoint S p (coordinates S P p z)))
      (originalPreferredChartTangentMap S p (coordinates S P p z)
        (fderiv ℝ (coordinates S P p) z v)) c
  rw [fixed_point S P p z hp,tangent_fixed_chart S P U hU hP p z v hz hp]

include hU hP in
theorem metric_fixed_chart (p : Complement S.completion) (z v t : Model 4)
    (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    originalPreferredChartTensor S p (coordinates S P p z)
      (fderiv ℝ (coordinates S P p) z v) (fderiv ℝ (coordinates S P p) z t)=
      S.metricData.metric.tensor (P z) (mfderiv (𝓡 4) (𝓡 4) P z v)
        (mfderiv (𝓡 4) (𝓡 4) P z t) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  rw [originalPreferredChartTensor_apply,
    tangent_fixed_chart S P U hU hP p z v hz hp,
    tangent_fixed_chart S P U hU hP p z t hz hp]
  have he : (extChartAt (𝓡 4) p).symm (coordinates S P p z)=P z :=
    (extChartAt (𝓡 4) p).left_inv hp
  rw [he]

#print axioms tangent_fixed_chart
#print axioms tensor_readback
#print axioms coefficient_read
#print axioms metric_fixed_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointReadbacks

end
end P043GlobalPhysicalReadbacksAssemblyPart2

/-! Preserved helper: P043OriginalPhysicalEndEnergy. -/
section P043GlobalPhysicalReadbacksAssemblyPart3

/-! Actual full physical-boundary product-end energy domination. The
original patched-cone factor is pushed through its literal boundary
inclusion. The original source and genuine target graph norms are used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalPhysicalEndEnergy
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P036OriginalTargetDensity NativeFiniteJets P043OriginalEnergyReadback
open P043OriginalCollarSliceMeasure
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
  P043OriginalCollarSliceMeasure.originalBoundaryRegularMeasurable
  P043OriginalCollarSliceMeasure.originalBoundaryRegularBorel
universe u
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

def physicalEndPoint (S : ASDSetup.Raw.{u} d n omega) (side : Bool) :
    UnitS3×Completion.PositiveTime → Completion.Ambient d :=
  ASDGeometry.openEndMap (d:=d) side

def physicalEndMeasure (K : Representative) (nu : ℝ) (side : Bool) :
    Measure (UnitS3×Completion.PositiveTime) :=
  (physicalBoundaryMeasure (ASDGeometry.endKnot (K:=K) side) nu).prod nativeEndTailTimeMeasure

variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

theorem physicalEndPoint_continuous (side : Bool) : Continuous (physicalEndPoint S side) := by
  cases side with
  | false => exact S.completion.innerOpenEnd_openEmbedding.continuous
  | true => exact S.completion.outerOpenEnd_openEmbedding.continuous

theorem physical_pushforward (side : Bool) :
    Measure.map (physicalEndPoint S side) (physicalEndMeasure K (n:ℝ) side)=
      Measure.map (originalInclusion S ∘ nativeProductEndPoint S.completion side)
        (nativeProductEndTailMeasure K (n:ℝ) side) := by
  letI := patchedConeMeasure_sigmaFinite (ASDGeometry.endKnot (K:=K) side) (n:ℝ)
  letI := nativeEndTailTimeMeasure_sigmaFinite
  let q : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K:=K) side) × Completion.PositiveTime →
        UnitS3×Completion.PositiveTime := Prod.map Subtype.val id
  have hqt : Continuous q :=
    ((show Continuous (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K:=K) side) → UnitS3) from continuous_subtype_val).prodMap
      continuous_id)
  have hq := hqt.measurable
  have hm : physicalEndMeasure K (n:ℝ) side=
      Measure.map q (nativeProductEndTailMeasure K (n:ℝ) side) := by
    simpa only [physicalEndMeasure,physicalBoundaryMeasure,nativeProductEndTailMeasure,
      Measure.map_id,q] using
      (Measure.map_prod_map
        (f := (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K:=K) side) → UnitS3))
        (g := (id : Completion.PositiveTime → Completion.PositiveTime))
        (patchedConeMeasure (ASDGeometry.endKnot (K:=K) side) (n:ℝ))
        nativeEndTailTimeMeasure
        (show Continuous (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K:=K) side) → UnitS3) from continuous_subtype_val).measurable
        measurable_id)
  rw [hm,Measure.map_map (physicalEndPoint_continuous S side).measurable hq]
  rfl

include hS

theorem ambient_domination (anchor : Circle) (side : Bool) :
    Measure.map (physicalEndPoint S side) (physicalEndMeasure K (n:ℝ) side)≤
      originalFullMeasure S := by
  rw [physical_pushforward]
  exact P043OriginalEndEnergy.ambient_domination S hS anchor side

theorem integral_end_le (anchor : Circle) (side : Bool)
    (e : Completion.Ambient d → ℝ) (he : Continuous e)
    (hpos : ∀ p,0≤e p) (hint : Integrable e (originalFullMeasure S)) :
    (∫ p,e (physicalEndPoint S side p) ∂physicalEndMeasure K (n:ℝ) side)≤
      ∫ p,e p ∂originalFullMeasure S := by
  calc
    _ = ∫ p,e p ∂Measure.map (physicalEndPoint S side)
        (physicalEndMeasure K (n:ℝ) side) :=
      (integral_map_of_stronglyMeasurable (μ := physicalEndMeasure K (n:ℝ) side)
        (physicalEndPoint_continuous S side).measurable he.stronglyMeasurable).symm
    _ ≤ _ := integral_mono_measure (ambient_domination S hS anchor side)
      (Filter.Eventually.of_forall hpos) hint

theorem source_energy_end_le (anchor : Circle) (side : Bool)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (a : OriginalCore S 1 R1) :
    (∫ p,energy S hS R1 S.order a (physicalEndPoint S side p)
      ∂physicalEndMeasure K (n:ℝ) side)≤‖retainedSourceCoreMap S hS R1 a‖^2 := by
  rw [source_norm_sq_integral S hS R1 a]
  exact integral_end_le S hS anchor side _
    (energy_spec S hS R1 S.order a).1
    (energy_nonneg S hS R1 S.order a)
    (energy_spec S hS R1 S.order a).2.2.1

theorem target_energy_end_le (anchor : Circle) (side : Bool)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (a : Analytic.A07.targetCore S hS R0 Ra) :
    (∫ p,targetEnergy S hS (S.order-1) R0 Ra R2 a (physicalEndPoint S side p)
      ∂physicalEndMeasure K (n:ℝ) side)≤‖Analytic.A07.coreMap S hS R0 Ra R2 a‖^2 := by
  rw [target_norm_sq_integral S hS R0 Ra R2 a]
  exact integral_end_le S hS anchor side _
    (P043OriginalTargetEndEnergy.targetEnergy_continuous S hS (S.order-1) R0 Ra R2 a)
    (P043OriginalTargetEndEnergy.targetEnergy_nonneg S hS (S.order-1) R0 Ra R2 a)
    (targetEnergy_integrable S hS (S.order-1) R0 Ra R2 a)

#print axioms physical_pushforward
#print axioms source_energy_end_le
#print axioms target_energy_end_le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalPhysicalEndEnergy

end
end P043GlobalPhysicalReadbacksAssemblyPart3

/-! Preserved helper: P043GlobalRefinementTargetReadback. -/
section P043GlobalPhysicalReadbacksAssemblyPart4


/-! Literal old-core readings of genuine scalar and two-form descent.
Both comparisons use actual finite-refinement point charts. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRefinementTargetReadback
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043QuotientAtlasAllRefinement
open P043CoreCapCylinderAlternatingTransport P043CoreCapCylinderRefinementTarget
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))
local notation "Cs" => charts I C base base_zero base_add dichotomy
variable {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : P043LocalQuotientAtlas.CoverData I
    (P043QuotientAtlasAllRefinement.charts I C base base_zero base_add dichotomy) base X)
local notation "A0" => ofDiffeomorphicCover I C covers
local notation "A1" => P043LocalQuotientAtlas.atlas I Cs base D
local notation "V0" => nativeFibres x d S hS hAb anchor A0
local notation "V1" => nativeFibres x d S hS hAb anchor A1
local notation "B0" => nativeCoefficients x d S hS hAb anchor A0
local notation "B1" => P043LocalQuotientCoefficients.adjoint x d S hS hAb anchor D26 I Cs base D
local notation "Ro0" => nativeOrdered x d S hS hAb anchor A0
local notation "Ro1" => P043LocalQuotientCoefficients.ordered x d S hS hAb anchor D26 I Cs base D
local notation "Ra0" => nativeAlternating x d S hS hAb anchor A0 2
local notation "Ra1" => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26 I Cs base D 2
local notation "OC" q => OrderedCore x d S hS hAb anchor I C covers q
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I Cs base D q
local notation "AC0" => ActualNativeCores.TwoForm A0 V0 B0 Ra0
local notation "AC1" => ActualNativeCores.TwoForm A1 V1 B1 Ra1



theorem old_downOrdered {q : ℕ} (s : OC q)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s) :
    P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26 I C covers base
      base_zero base_add dichotomy D
      (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs)=s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := P043RotationRestrictedCore.pointIndex I C i z hz
  have hp := P043RotationRestrictedCore.pointIndex_target I C base base_zero base_add dichotomy i z hz
  change (P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy D
      (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs)).val p.1 z=_
  rw [P043RotationRefinementEnergy.oldCore_read x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy D _ p z hp,
    downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs p z hp]
  rfl


theorem old_downTwo (s : AC0)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base
      (NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2) s)) :
    P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26 I C covers base
      base_zero base_add dichotomy D
      (NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2)
        (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs))=
      NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2) s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := P043RotationRestrictedCore.pointIndex I C i z hz
  have hp := P043RotationRestrictedCore.pointIndex_target I C base base_zero base_add dichotomy i z hz
  change (P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy D
      (NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2)
        (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs))).val p.1 z=_
  rw [P043RotationRefinementEnergy.oldCore_read x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy D _ p z hp]
  change ((downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs).val p z).toContinuousMultilinearMap=_
  rw [downTwo_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs p z hp]
  rfl

#print axioms old_downOrdered
#print axioms old_downTwo
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRefinementTargetReadback

end
end P043GlobalPhysicalReadbacksAssemblyPart4
