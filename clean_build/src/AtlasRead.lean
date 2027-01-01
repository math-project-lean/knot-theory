import K036ExplicitApplication
import K036TargetAllOrders
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import CylinderTargetInverse
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)


open P036OriginalTargetDensity P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

open P037Hodge P037BandFields ASDAdjoint

open ASDGeometry ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
open Knot036.Return
variable (pos : PositiveNormalConvention S)


open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037SameWitness KnotHolonomy.P036OriginalNativeHodgeData
variable (w : Paired x d n S hn anchor)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)


namespace Incoming

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .incomingCylinder j
variable (γ δ : ℝ)

local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)

open P043OriginalIncomingInverseGeometry
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26


local notation "coreA" => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w
local notation "rho" => toRetained x d n hn S hS hAb anchor D26 pos w hR tau 
local notation "Hf" => P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 δ (-δ)
local notation "Ig" => fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau 
local notation "ord₂" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "oa" => Analytic.A07.targetCore S hS R0 Ra


theorem forward_old (a : oa) :
    let z := k036_call (runLinear (Hf)) [a]
    k036_call (P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26 (q := 0)) [z.1] = k036_call (coreA R0) [a.1] ∧
    k036_call (P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26 (q := 2)) [k036_call (runLinear (TZ)) [z.2]] =
      k036_call (coreA R2) [k036_call (runLinear (ord₂)) [a.2.val]] := by
  k036_done And.intro
    (k036_call (P043GlobalIncomingTargetReadback.old_scalar x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26 δ (-δ)) [a])
    (k036_call (P043GlobalIncomingTargetReadback.old_two x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26 δ (-δ)) [a])

theorem backward_read (z : (C).TargetCore) :
    (k036_call (Ig) [z]).1 = k036_call (rho R0) [z.1] ∧
    k036_call (runLinear (ord₂)) [(k036_call (Ig) [z]).2.val] =
      k036_call (rho R2) [k036_call (runLinear (TZ)) [z.2]] := by
  k036_done And.intro
    (k036_call (scalar_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau) [z])
    (k036_call (two_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau) [z])

#print axioms forward_old
#print axioms backward_read

end Incoming

namespace Outgoing

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .outgoingCylinder j
variable (γ δ : ℝ)

local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26


local notation "coreA" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w
local notation "rho" => toRetained x d n hn S hS hAb anchor D26 pos w 
local notation "Hf" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 δ (-δ)
local notation "Ig" => fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ 
local notation "ord₂" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "oa" => Analytic.A07.targetCore S hS R0 Ra


theorem forward_old (a : oa) :
    let z := k036_call (runLinear (Hf)) [a]
    k036_call (P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26 (q := 0)) [z.1] = k036_call (coreA R0) [a.1] ∧
    k036_call (P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26 (q := 2)) [k036_call (runLinear (TZ)) [z.2]] =
      k036_call (coreA R2) [k036_call (runLinear (ord₂)) [a.2.val]] := by
  k036_done And.intro
    (k036_call (P043GlobalOutgoingTargetReadback.old_scalar x d n S hS hAb pos anchor hn w Ra R2 R0 D26 δ (-δ)) [a])
    (k036_call (P043GlobalOutgoingTargetReadback.old_two x d n S hS hAb pos anchor hn w Ra R2 R0 D26 δ (-δ)) [a])

theorem backward_read (z : (C).TargetCore) :
    (k036_call (Ig) [z]).1 = k036_call (rho R0) [z.1] ∧
    k036_call (runLinear (ord₂)) [(k036_call (Ig) [z]).2.val] =
      k036_call (rho R2) [k036_call (runLinear (TZ)) [z.2]] := by
  k036_done And.intro
    (k036_call (scalar_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [z])
    (k036_call (two_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [z])

#print axioms forward_old
#print axioms backward_read

end Outgoing

end Knot036.Atlas
end
