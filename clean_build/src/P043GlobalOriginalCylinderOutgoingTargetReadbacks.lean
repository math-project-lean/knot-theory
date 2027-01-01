import P053KernelApplication
import P037DeferredProofConversion
import P043OriginalOutgoingPhysicalTargetValueLiteralAudit
import P043OriginalOutgoingPhysicalDownTargetValue
import P043IncomingActualTwoInclusion
set_option linter.unusedSectionVars false

set_option maxErrors 1 -- Diagnostic first-error reporting; all proof/kernel/resource options stay unchanged.


/-! Preserved helper: P043GlobalOutgoingTargetReadback. -/
section P043GlobalOriginalForwardEnergyAssemblyPart5


/-! The outgoing original two-form term has exactly both physical slots.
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingTargetReadback
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative
open P043RotationNativeCoordinates P039FlatSignedSource P043RotationPhysicalCutoff
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderCore
open P043OriginalOutgoingCylinderTarget P043NativeLocalTensorDescent
open P043OriginalOutgoingCylinderHodge
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "A" => ofDiffeomorphicCover J C cv
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Rout" => nativeOrdered x d S hS hAb anchor A 2
local notation "Raout" => nativeAlternating x d S hS hAb anchor A 2
local notation "AC" => ActualNativeCores.TwoForm A V B Raout
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)

p043_original_cylinder_observe "cylinder_005_two_inclusion"
theorem two_inclusion (s : OriginalAlternatingCore S Ra) :
    NativeTargetJets.alternatingCoreToOrdered Raout Rout
      (twoLinear x d n S hS hAb pos anchor hn w Ra R2 s)=
      core x d n S hS hAb pos anchor hn w R2
        (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) := by
  let a := twoLinear x d n S hS hAb pos anchor hn w Ra R2 s
  let b := core x d n S hS hAb pos anchor hn w R2
    (NativeTargetJets.alternatingCoreToOrdered Ra R2 s)
  apply NativeCompactCore.ext_on
  intro i z hz
  have hleft : ContDiffOn ℝ ∞ (fun y=>(a.val i y).toContinuousMultilinearMap) ((C i).target) :=
    NativeCompactCore.core_smooth (NativeTargetJets.alternatingCoreToOrdered Raout Rout a) i
  have he : EqOn (fun y=>(a.val i y).toContinuousMultilinearMap) (b.val i)
      ((C i).target∩regularSet J C O i) := by
    intro y hy
    by_cases hlo : ((C i).symm y).2≤2+w.B.gamma/3
    · change ((twoLinear x d n S hS hAb pos anchor hn w Ra R2 s).val i y).toContinuousMultilinearMap=_
      rw [two_low x d n S hS hAb pos anchor hn w Ra R2 s i y hy.1 hy.2.2 hlo]
      change (0 : NativeOrdered 4 2 V0)=b.val i y
      rw [core_read x d n S hS hAb pos anchor hn w R2 _ i y hy.1 hy.2.2,
        tensor_low x d n S hS hAb anchor R2 _ hn w.B _ hlo]
      ext v
      rfl
    have ht : 2<((C i).symm y).2 := by
      have hg : 0 < w.B.gamma := w.B.gamma_pos
      have hh := lt_of_not_ge hlo
      linarith
    have hr : ((C i).symm y).1.val.2∉range d.representative := by
      rcases hy.2.2 with hl|hr
      · exact False.elim ((not_lt_of_ge ht.le) hl)
      · exact hr
    let p : active x d n := ⟨(C i).symm y,hr,by
      change (0 : ℝ) < ((C i).symm y).2
      exact lt_trans (by norm_num : (0 : ℝ) < 2) ht⟩
    let T := gOutgoing x d n S hn anchor w.B p.val •
      positivePull x d n S hS hAb anchor hn p i y
        (physicalAlternating S Ra s (point x d n S p))
    have hb : b.val i y=T.toContinuousMultilinearMap := by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      apply ContinuousMultilinearMap.ext
      intro v
      rw [core_read x d n S hS hAb pos anchor hn w R2 _ i y hy.1 hy.2.2,
        tensor_active x d n S hS hAb anchor R2 _ hn w.B p]
      change gOutgoing x d n S hn anchor w.B p.val •
        regularTensor x d n S hS hAb anchor R2
          (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) p
            (fun k=>mfderiv (𝓡 4) J (C i).symm y (v k))=T v
      have hregular := regularTensor_apply x d n S hS hAb anchor R2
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
          (physicalFrame x d n S hS hAb anchor p).symm b) hphysical
      have hpull := positivePull_read x d n S hS hAb anchor hn p i y hy.1
        (physicalAlternating S Ra s (point x d n S p)) v
      exact congrArg (fun b : V0 => gOutgoing x d n S hn anchor w.B p.val • b)
        ((hregular.trans hcolour).trans hpull.symm)
    change ((twoLinear x d n S hS hAb pos anchor hn w Ra R2 s).val i y).toContinuousMultilinearMap=_
    rw [two_active_read x d n S hS hAb pos anchor hn w Ra R2 s p i y hy.1 rfl]
    exact hb.symm
  exact he.of_subset_closure hleft.continuousOn (NativeCompactCore.core_smooth b i).continuousOn
    inter_subset_left (chart_dense x d n S hS anchor hn w i (C i).target (C i).open_target (Subset.refl _)) hz


variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "orbitType" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalOutgoingPhysicalForward.targetLinear
  x d n S hS hAb pos anchor hn w D26 Ra R2 R0 delta mu
local notation "old" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
variable (s : Analytic.A07.targetCore S hS R0 Ra)

p043_original_cylinder_observe "cylinder_006_old_scalar"
theorem old_scalar : old (forward s).1=core x d n S hS hAb pos anchor hn w R0 s.1 := by
  have hforward := P043OriginalOutgoingPhysicalForward.targetLinear_downTarget_value
    x d n S hS hAb pos anchor hn w D26 Ra R2 R0 delta mu s
  have hFirst := congrArg Prod.fst hforward
  have holdForward := congrArg
    (P043RotationCylinderRefinementEnergy.Outgoing.oldCore
      x d n hn S hS hAb anchor w.B D26 (q := 0)) hFirst
  have hold := P043GlobalRefinementTargetReadback.old_downOrdered x d S hS hAb anchor D26 J C cv F h0 ha orbitType D
    (targetLinear x d n S hS hAb pos anchor hn w Ra R2 R0 s).1
    (target_scalar_signed x d n S hS hAb pos anchor hn w Ra R2 R0 D26 s)
  exact holdForward.trans hold


p043_original_cylinder_observe "cylinder_007_old_two"
theorem old_two : old (P043NativeEnergyIntegration.targetTwo Q (forward s).2)=
    core x d n S hS hAb pos anchor hn w R2 (NativeTargetJets.alternatingCoreToOrdered Ra R2 s.2.val) := by
  have hforward := P043OriginalOutgoingPhysicalForward.targetLinear_downTarget_value
    x d n S hS hAb pos anchor hn w D26 Ra R2 R0 delta mu s
  have hSecond := congrArg Prod.snd hforward
  have hNativeTwo := congrArg (P043NativeEnergyIntegration.targetTwo Q) hSecond
  have holdForward := congrArg
    (P043RotationCylinderRefinementEnergy.Outgoing.oldCore
      x d n hn S hS hAb anchor w.B D26 (q := 2)) hNativeTwo
  have h := P043GlobalRefinementTargetReadback.old_downTwo x d S hS hAb anchor D26 J C cv F h0 ha orbitType D
    (targetLinear x d n S hS hAb pos anchor hn w Ra R2 R0 s).2.val
    (target_two_signed x d n S hS hAb pos anchor hn w Ra R2 R0 D26 s)
  exact holdForward.trans (h.trans (two_inclusion x d n S hS hAb pos anchor hn w Ra R2 s.2.val))


#print axioms two_inclusion
#print axioms old_scalar
#print axioms old_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingTargetReadback


end
end P043GlobalOriginalForwardEnergyAssemblyPart5

