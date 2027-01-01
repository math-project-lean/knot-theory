import P043IncomingWholeTwoReadback

set_option maxErrors 1 -- Diagnostic first-error reporting; all proof/kernel/resource options stay unchanged.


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
local instance incomingTwoNormed : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance incomingTwoInner : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalIncomingPhysicalForward.targetLinear
  x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 delta mu
local notation "old" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
variable (s : Analytic.A07.targetCore S hS R0 Ra)


private def old_two_left
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [nz : NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
      (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
      (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
      (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
      (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
      (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
      (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
      (s : Analytic.A07.targetCore S hS R0 Ra) :
    OrderedCore x d S hS hAb anchor SphereTimeModel P043IncomingCylinderAtlas.oldCharts
      P043IncomingCylinderAtlas.oldCharts_cover 2 := by
  let z := (P043OriginalIncomingPhysicalForward.targetLinear
    x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 delta mu).toFun s
  let r := P043NativeEnergyIntegration.targetTwo
    (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu) z.2
  p053_kernel_application (P043RotationCylinderRefinementEnergy.Incoming.oldCore
    x d n hn S hS hAb anchor w.B D26 (q := 2)) [r]

p043_original_cylinder_observe "cylinder_003_old_two_original_full20_literal"
private theorem p043IncomingWholeOldTwoOriginalLiteral
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [nz : NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
      (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
      (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
      (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
      (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
      (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
      (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
      (s : Analytic.A07.targetCore S hS R0 Ra) :
    old_two_left x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26 delta mu s =
      P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w (r := 2) R2
        (NativeTargetJets.alternatingCoreToOrdered Ra R2 s.2.val) := by
  p053_kernel_application (@old_two.{u})
    [x,d,n,nz,S,hS,hAb,pos,anchor,hR,tau,hn,w,Ra,R2,R0,D26,delta,mu,s]

#print axioms p043IncomingWholeOldTwoOriginalLiteral


#print axioms two_inclusion
#print axioms old_scalar
#print axioms old_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingTargetReadback


end
end P043GlobalOriginalForwardEnergyAssemblyPart2

