import K036ExplicitApplication
import K036PhysicalReturn
import TwinSquare
import AtlasRead
import OriginalPhysicalSquare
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



open P043OriginalProductCores
attribute [local instance] originalA07Add
variable (hR : ReductionEndCondition S.bundle S.normalReduction)
    (tau : capAttachmentTimeOpen x d)
    (di do₀ : ℝ)
local notation "a₀" => Analytic.A07.targetCore S hS R0 Ra
local notation "ord₂" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "zᵢ" => Incoming.fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 di hR tau
local notation "zₒ" => Outgoing.fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 do₀
local notation "U" => P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "B₀" => SelectedOutput.fromClosed x d n S hS hAb anchor hn w pos hR
local notation "hi₀" => P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 di (-di)
local notation "ho₀" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 do₀ (-do₀)
local notation "zi" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 di (-di)
local notation "zo" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 do₀ (-do₀)
local notation "ti" => P043NativeEnergyIntegration.targetTwo (zi)
local notation "to₂" => P043NativeEnergyIntegration.targetTwo (zo)

private theorem assemble_target (a b c e : a₀)
    (h₀ : b.1 + (c.1 + e.1) = a.1)
    (h₂ : (ord₂) b.2.val + ((ord₂) c.2.val + (ord₂) e.2.val) = (ord₂) a.2.val) :
    b + (c + e) = a := by
  have hu := (ord₂).map_add b.2.val (c.2.val+e.2.val)
  have hv := (ord₂).map_add c.2.val e.2.val
  have htot := hu.trans ((congrArg (fun t => (ord₂) b.2.val + t) hv).trans h₂)
  apply Prod.ext h₀
  apply Subtype.ext
  apply NativeCompactCore.ext_on
  intro i z _
  apply ContinuousAlternatingMap.ext
  intro v
  k036_done congrArg (fun t : OriginalCore S 2 R2 => t.val i z v) htot


theorem original_diagonal (a : a₀) :
    k036_call (B₀) [(U) a.1 a.2, R0, Ra, R2] +
      (k036_call (zᵢ) [k036_call (runLinear (hi₀)) [a]] + k036_call (zₒ) [k036_call (runLinear (ho₀)) [a]]) = a := by
  let i : (zi).TargetCore := k036_call (runLinear (hi₀)) [a]
  let o : (zo).TargetCore := k036_call (runLinear (ho₀)) [a]
  let b := k036_call (B₀) [(U) a.1 a.2, R0, Ra, R2]
  let c := k036_call (zᵢ) [i]
  let e := k036_call (zₒ) [o]
  let hI := k036_call (Incoming.forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 di hR tau) [a]
  let hO := k036_call (Outgoing.forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 do₀) [a]
  let hbI := k036_call (Incoming.backward_read x d n hn S hS hAb anchor D26 pos w R0 Ra R2 di hR tau) [i]
  let hbO := k036_call (Outgoing.backward_read x d n hn S hS hAb anchor D26 pos w R0 Ra R2 do₀) [o]
  let hf := k036_call (SelectedOutput.original_physical_square x d n S hS hAb anchor hn w pos hR R0 Ra R2) [a]
  let h₀ := k036_call (assembled_rank x d n hn S hS hAb anchor D26 pos w hR tau R0)
    [a.1, b.1, c.1, e.1, i.1, o.1,
     hI.1, hO.1, hbI.1, hbO.1, (fun p : KnotHolonomy.FullContracts20261013.ASDGeometry.Complement S.completion => (hf p).1)]
  let h₂ := k036_call (assembled_rank x d n hn S hS hAb anchor D26 pos w hR tau R2)
    [(ord₂) a.2.val, (ord₂) b.2.val, (ord₂) c.2.val, (ord₂) e.2.val,
     (ti) i.2, (to₂) o.2, hI.2, hO.2, hbI.2, hbO.2,
     (fun p : KnotHolonomy.FullContracts20261013.ASDGeometry.Complement S.completion => (hf p).2)]
  k036_bind (assemble_target x d n S hS R0 Ra R2) from_slots [a, b, c, e, h₀, h₂]

#print axioms original_diagonal
end Knot036.Atlas
end
