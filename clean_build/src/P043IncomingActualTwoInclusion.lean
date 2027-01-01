import P043GlobalRegularEnergyAssembly
import P043CylinderCutoffCovariantBounds
import P043GlobalLocalEnergyTools
import P043OriginalIncomingPhysicalTarget
import P043OriginalIncomingPhysicalTargetValue
import P043NativeEnergyIntegration
import P043OriginalOutgoingPhysicalSource
import P043OriginalOutgoingPhysicalForward
import P043GlobalOrderedChannelEnergy
import P043GlobalEndIntegrationAssembly
import P043GlobalCylinderEnergy



namespace P043OriginalCylinderDiagnosticObserver
open Lean Elab Command
syntax (name := p043OriginalCylinderObserve) "p043_original_cylinder_observe " str command : command
@[command_elab p043OriginalCylinderObserve]
def elabObserver : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  try
    elabCommand stx[2]
  finally
    let st : Lean.Elab.Command.State ← get
    let mut rows : Array Lean.Json := #[]
    let mut errors : Nat := 0
    let mut warnings : Nat := 0
    for msg in st.messages.toList do
      if msg.severity == .error then
        errors := errors + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "error"),
          ("text", Lean.toJson (← msg.toString))])
      else if msg.severity == .warning then
        warnings := warnings + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "warning"),
          ("text", Lean.toJson (← msg.toString))])
    pure ()
end P043OriginalCylinderDiagnosticObserver

namespace P043CylinderWholeConstantType
open Lean Meta Elab Term in
elab "p043_cylinder_whole_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const _ _ := value.consumeMData
    | throwError "Whole cylinder type header requires an unapplied constant"
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar then
    throwError "Unresolved metavariables in whole cylinder type header"
  return type
end P043CylinderWholeConstantType

/-! Preserved helper: P043GlobalIncomingTargetReadback. -/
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
local instance givenCylinderGroup : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance givenCylinderProduct : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)

p043_original_cylinder_observe "cylinder_001_two_inclusion"
theorem two_inclusion (s : OriginalAlternatingCore S Ra) :
    NativeTargetJets.alternatingCoreToOrdered Raout Rout
      (twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s)=
      core x d n S hS hAb anchor hR tau hn w R2
        (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) := by
  let a := twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s
  let b := core x d n S hS hAb anchor hR tau hn w R2
    (NativeTargetJets.alternatingCoreToOrdered Ra R2 s)
  apply NativeCompactCore.ext_on
  intro i z hz
  have hleft : ContDiffOn ℝ ∞ (fun y=>(a.val i y).toContinuousMultilinearMap) ((C i).target) :=
    NativeCompactCore.core_smooth (NativeTargetJets.alternatingCoreToOrdered Raout Rout a) i
  have he : EqOn (fun y=>(a.val i y).toContinuousMultilinearMap) (b.val i)
      ((C i).target∩regularSet J C O i) := by
    intro y hy
    by_cases hlo : ((C i).symm y).2≤2+w.B.gamma/3
    · change ((twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s).val i y).toContinuousMultilinearMap=_
      rw [two_low x d n S hS hAb anchor hR tau hn w Ra R2 s i y hy.1 hy.2.2 hlo]
      change (0 : NativeOrdered 4 2 V0)=b.val i y
      rw [core_read x d n S hS hAb anchor hR tau hn w R2 _ i y hy.1 hy.2.2,
        tensor_low x d n S hS hAb anchor hR tau R2 _ hn w.B _ hlo]
      ext v
      rfl
    have ht : 2<((C i).symm y).2 := by
      have hg : 0 < w.B.gamma := w.B.gamma_pos
      have hh := lt_of_not_ge hlo
      linarith
    have hr : KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001.incomingNativeSphereMap n ((C i).symm y).1∉range KnotHolonomy.Unknotting.KnotType.unknotRepresentative := by
      rcases hy.2.2 with hl|hr
      · exact False.elim ((not_lt_of_ge ht.le) hl)
      · exact hr
    let p : active := ⟨(C i).symm y,
      (fun ha=>hr ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n _).mpr ha)),by
        change (0:ℝ)<((C i).symm y).2
        exact lt_trans (by norm_num : (0:ℝ)<2) ht⟩
    let T := gIncoming x d n S hn anchor w.B p.val •
      positivePull x d n S hS hAb anchor hR tau p i y
        (physicalAlternating S Ra s (point x d n S p))
    have hb : b.val i y=T.toContinuousMultilinearMap := by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      apply ContinuousMultilinearMap.ext
      intro v
      rw [core_read x d n S hS hAb anchor hR tau hn w R2 _ i y hy.1 hy.2.2,
        tensor_active x d n S hS hAb anchor hR tau R2 _ hn w.B p]
      change gIncoming x d n S hn anchor w.B p.val •
        regularTensor x d n S hS hAb anchor hR tau R2
          (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) p
            (fun k=>mfderiv (𝓡 4) J (C i).symm y (v k))=T v
      have hregular := regularTensor_apply x d n S hS hAb anchor hR tau R2
        (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) p
        (fun a=>mfderiv (𝓡 4) J (C i).symm y (v a))
      have hphysical := congrArg
        (fun Q : ContinuousMultilinearMap ℝ
            (fun _ : Fin 2 => TangentSpace (𝓡 4) (point x d n S p))
            (Fiber S.bundle (point x d n S p)) =>
          Q (fun a=>mfderiv J (𝓡 4) (point x d n S) p
            (mfderiv (𝓡 4) J (C i).symm y (v a))))
        (physicalTensor_orderedAlternating S Ra R2 s (point x d n S p))
      have hcolour := congrArg
        (fun b : Fiber S.bundle (point x d n S p) =>
          inverseColour x d n S hS hAb anchor hR tau p
            ((P026Ordinary.actualOriginalFrame S.bundle (point x d n S p)).symm b)) hphysical
      have hpull := positivePull_read x d n S hS hAb anchor hR tau p i y hy.1
        (physicalAlternating S Ra s (point x d n S p)) v
      have hfibre := P043OriginalIncomingPhysicalFibre.fibre_read
        x d n S hS hAb anchor hR tau p
        ((physicalAlternating S Ra s (point x d n S p))
          (fun a=>mfderiv J (𝓡 4) (point x d n S) p
            (mfderiv (𝓡 4) J (C i).symm y (v a))))
      exact congrArg (fun b : V0 => gIncoming x d n S hn anchor w.B p.val • b)
        ((hregular.trans hcolour).trans (hpull.trans hfibre).symm)
    change ((twoLinear x d n S hS hAb anchor hR tau hn w Ra R2 s).val i y).toContinuousMultilinearMap=_
    have hread := two_active_read x d n S hS hAb anchor hR tau hn w Ra R2 s p i y hy.1 rfl
    exact (congrArg (fun Q : E4 [⋀^Fin 2]→L[ℝ]V0 => Q.toContinuousMultilinearMap) hread).trans hb.symm
  exact he.of_subset_closure hleft.continuousOn (NativeCompactCore.core_smooth b i).continuousOn
    inter_subset_left (chart_dense x d n S hS anchor hn w i (C i).target (C i).open_target (Subset.refl _)) hz


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingTargetReadback

end
end P043GlobalOriginalForwardEnergyAssemblyPart2
