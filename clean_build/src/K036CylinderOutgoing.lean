import K036ExplicitApplication
import K036CylinderAlgebra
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
  let _ := capFilled_t2Space x d n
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


open private combine_pair combine_zero from K036CylinderAlgebra
open P043RotationOriginalEndPartition

namespace Outgoing

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .outgoingCylinder j
local notation "Y" => OutgoingCylinder x d n
variable (γ δ : ℝ)

local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)
local notation "dep" => deep x d n
local notation "pp" => posting x d n S


local notation "Hf" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 δ (-δ)
local notation "Ig" => fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ 
local notation "ord₂" => NativeTargetJets.alternatingCoreToOrdered Ra R2


local notation "zf" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 δ (-δ) δ (-δ)
local notation "zf'" => Back.Outgoing.fromCylinder x d n hn S hS hAb anchor w.B D26 δ

theorem cylinder_diagonal (s : (C).TargetCore) :
    k036_call (runLinear (Hf)) [k036_call (Ig) [s]] + k036_call (runLinear (zf)) [k036_call (zf') [s]] = s := by
  let a := k036_call (Ig) [s]
  let b := k036_call (runLinear (Hf)) [a]
  let c := k036_call (runLinear (zf)) [k036_call (zf') [s]]
  let hu := k036_call (forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [a]
  let hv := k036_call (backward_read x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [s]
  let hf := k036_call (Back.Outgoing.cylinder_roundtrip_tangent x d n hn S hS hAb anchor w.B D26 δ) [s]
  let hz := k036_call (pair_diagonal x d n hn S hS hAb anchor D26 pos w R0)
    [a.1, b.1, c.1, s.1, hv.1, hu.1, fun p : Y => (hf p).1]
  let ht := k036_call (pair_diagonal x d n hn S hS hAb anchor D26 pos w R2)
    [(ord₂) a.2.val, (TZ) b.2, (TZ) c.2, (TZ) s.2, hv.2, hu.2, fun p : Y => (hf p).2]
  p053_kernel_application (combine_pair (C)) [b, c, s, hz, ht]

variable (δ' : ℝ)
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "DOpp" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ' (-δ')
local notation "ordOpp" => P043NativeEnergyIntegration.targetTwo (DOpp)
local notation "Iopp" => Knot036.Atlas.Incoming.fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ' hR tau 

local notation "ownRank" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "otherRank" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "ownOld" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "ownCore" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w
local notation "otherRetained" => Knot036.Atlas.Incoming.toRetained x d n hn S hS hAb anchor D26 pos w hR tau

private theorem cross_rank {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r)
    (z : (otherRank) r) (a : OriginalCore S r R) (b : (ownRank) r)
    (ha : a = (otherRetained) R z) (hb : (ownOld) b = (ownCore) R a) : b = 0 := by
  subst a
  refine lift_vanish x d n hn S hS hAb anchor D26 pos w R ((otherRetained) R z) b ?_ hb
  intro p
  exact Knot036.Atlas.Incoming.backward_outside x d n hn S hS hAb anchor D26 pos w hR tau R z
    ((pp) p) (fun h => Set.disjoint_left.mp (ranges_disjoint x d n S) h (mem_range_self p))

theorem cylinder_other (s : (DOpp).TargetCore) : k036_call (runLinear (Hf)) [k036_call (Iopp) [s]] = 0 := by
  let a := k036_call (Iopp) [s]
  let b := k036_call (runLinear (Hf)) [a]
  let hu := k036_call (forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [a]
  let hv := k036_call (Knot036.Atlas.Incoming.backward_read x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ' hR tau) [s]
  let hz := k036_call (cross_rank x d n hn S hS hAb anchor D26 pos w hR tau R0)
    [s.1, a.1, b.1, hv.1, hu.1]
  let ht := k036_call (cross_rank x d n hn S hS hAb anchor D26 pos w hR tau R2)
    [(ordOpp) s.2, (ord₂) a.2.val, (TZ) b.2, hv.2, hu.2]
  p053_kernel_application (combine_zero (C)) [b, hz, ht]

#print axioms cylinder_diagonal
#print axioms cylinder_other

end Outgoing

end Knot036.Atlas
end
