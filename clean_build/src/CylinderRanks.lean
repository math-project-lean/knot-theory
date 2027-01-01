import FrameTransfer
import AlignedCharts
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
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

open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open ASDCharacteristicNumbers ASDNormalConventions P037SameWitness
variable (pos : PositiveNormalConvention S)
    (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
    (w : Paired x d n S hn anchor)

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => SphereTimeModel
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "act" => incomingCylinderFiniteDiffeomorph n
local notation "az" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "aa" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ao" => P043PhysicalCylinderProjection.Incoming.orbit_type n


local notation "N₀" => P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "ncv" => P037OrientedGeometry.charts_cover (𝓡 4) N₀ cal
  (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)

local notation "Zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "QZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26
local notation "data" => P043IncomingCylinderAtlas.coverData n x d G.gamma G.gamma_pos G.gamma_lt_width.le

local notation "up" => P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26
  (I₀) (newC) (act) (data)

theorem signed_old {q : ℕ} (s : (QZ) q) :
    OrderedSigned x d S hS hAb anchor D26 (I₀) (oldC) (Zcv) (act) ((back) s) := by
  k036_done P043RotationRestrictedCore.lift_signed x d S hS hAb anchor D26 (I₀) (oldC)
    (Zcv) (act) (az) (aa) (ao) ((up) s).val ((up) s).property

local notation "QZ₁" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "old" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
local notation "hsig" => signed_old x d n hn S hS hAb anchor w.B D26

def toRetained (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d) {q : ℕ} (R : NativeOrderedTensorData (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) q) (s : (QZ₁) q) :
    OriginalCore S q R := by
  k036_done P043OriginalIncomingInverseCore.core x d n S hS hAb pos anchor hR tau hn w D26 R
    ((old) s) ((hsig) s)

theorem toRetained_physical (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d) {q : ℕ} (R : NativeOrderedTensorData (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) q) (s : (QZ₁) q) :
    physicalTensor S R (toRetained x d n hn S hS hAb anchor D26 pos w hR tau  R s) =
       P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B ((old) s) := by
  k036_done P043OriginalIncomingInverseCore.core_physical x d n S hS hAb pos anchor hR tau hn w D26 R
    ((old) s) ((hsig) s)

#print axioms signed_old
#print axioms toRetained
#print axioms toRetained_physical

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "act" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "az" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "aa" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ao" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn


local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : T2Space (GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn

local notation "Zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "QZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26
local notation "data" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor G

local notation "up" => P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26
  (I₀) (newC) (act) (data)

theorem signed_old {q : ℕ} (s : (QZ) q) :
    OrderedSigned x d S hS hAb anchor D26 (I₀) (oldC) (Zcv) (act) ((back) s) := by
  k036_done P043RotationRestrictedCore.lift_signed x d S hS hAb anchor D26 (I₀) (oldC)
    (Zcv) (act) (az) (aa) (ao) ((up) s).val ((up) s).property

local notation "QZ₁" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "old" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "hsig" => signed_old x d n hn S hS hAb anchor w.B D26

def toRetained {q : ℕ} (R : NativeOrderedTensorData (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) q) (s : (QZ₁) q) :
    OriginalCore S q R := by
  k036_done P043OriginalOutgoingInverseCore.core x d n S hS hAb pos anchor hn w D26 R
    ((old) s) ((hsig) s)

theorem toRetained_physical {q : ℕ} (R : NativeOrderedTensorData (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) q) (s : (QZ₁) q) :
    physicalTensor S R (toRetained x d n hn S hS hAb anchor D26 pos w  R s) =
       P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn w.B ((old) s) := by
  k036_done P043OriginalOutgoingInverseCore.core_physical x d n S hS hAb pos anchor hn w D26 R
    ((old) s) ((hsig) s)

#print axioms signed_old
#print axioms toRetained
#print axioms toRetained_physical

end Outgoing
end Knot036.Atlas
end
