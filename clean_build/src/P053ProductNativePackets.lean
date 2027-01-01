import P053FlatCutoffPackets
import P053FlatLowDegreeCore
import P053E28ProductFrames

/-! The same original two cylinders now supply actual compact inverse-frame
source and genuine-target packets. Local order one and the physical global
finite action remain separate; the latter is applied by the graph receiver. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 240000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductNativePackets
open P037NativeAtlas P037OriginalFlat P037OrientedGeometry P037ProductOriented P037ActualNative
open P053FlatCutoffPackets P053E28ProductFrames P038.Cutoffs
open Geometry Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
local notation "F" => InitialFibre x d S hS hAb anchor
local notation "inC" => charts SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData
local notation "inCover" => charts_cover SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData incomingCylinderCharts_cover
local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "inG" => incomingCylinderMetric x d n hn S hS
local notation "inB" => nativeCoefficients x d S hS hAb anchor inA
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def incomingHodge :=
  P053PositiveFlatHodge.hodge x d S hS hAb anchor SphereTimeModel inC inCover inG

theorem incoming_target_genuine (ia : IncomingChartIndex × Bool) (a : ℝ) (z : NativeE 4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (v : NativeE 12) :
    (incomingHodge x d n hn S hS hAb anchor).star ((ia.1,a),ia.2) z
      (incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z v).2 =
      (incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z v).2 := by
  unfold incomingHodge
  rw [P053PositiveFlatHodge.readback]
  exact incoming_physicalTargetInverse_genuine x d n hn S hS hAb anchor ia a z hz v

variable {ia : IncomingChartIndex × Bool} {a : ℝ} {K : Set (NativeE 4)}
  (c : NativeCutoff P037ProductOriented.incomingCylinderAtlas ((ia.1,a),ia.2) K)

def incomingSource :=
  sourceReconstruct x d S hS hAb anchor SphereTimeModel inC inCover incomingCylinderLaws c
    (incomingPhysicalSourceInverse x d n hn S hS hAb anchor ia a)
    (P053E28MetricFrames.physicalSourceInverse_smooth (A:=inA) inG inB std _)

def incomingTarget :=
  targetReconstruct x d S hS hAb anchor SphereTimeModel inC inCover inG incomingCylinderLaws c
    (incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a)
    (P053E28MetricFrames.physicalTargetInverse_smooth (A:=inA) inG inB std _)
    (incoming_target_genuine x d n hn S hS hAb anchor ia a)

theorem incomingSource_readback (f : SchwartzMap (NativeE 4) (NativeE 12)) :
    (incomingSource x d n hn S hS hAb anchor c f).val.val ((ia.1,a),ia.2) =
      P038NativePacket.average inA (fun _ => NativeOrdered 4 1 F)
        (nativeOrdered x d S hS hAb anchor inA 1).toNativeLinearTransport ((ia.1,a),ia.2)
        (fun z => c.value z • incomingPhysicalSourceInverse x d n hn S hS hAb anchor ia a z (f z)) :=
  source_readback x d S hS hAb anchor SphereTimeModel inC inCover incomingCylinderLaws c
    (incomingPhysicalSourceInverse x d n hn S hS hAb anchor ia a)
    (P053E28MetricFrames.physicalSourceInverse_smooth (A:=inA) inG inB std _) f

def incomingTarget_readback (f : SchwartzMap (NativeE 4) (NativeE 12)) :=
  target_readback x d S hS hAb anchor SphereTimeModel inC inCover inG incomingCylinderLaws c
    (incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a)
    (P053E28MetricFrames.physicalTargetInverse_smooth (A:=inA) inG inB std _)
    (incoming_target_genuine x d n hn S hS hAb anchor ia a) f

section Outgoing
variable (D : GG41OriginalSelection x d n S hn anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "outC" => charts OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn)
local notation "outCover" => charts_cover OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn) (outgoingCylinderCharts_cover x d hn)
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "outG" => outgoingCylinderMetric x d n hn S anchor D
local notation "outB" => nativeCoefficients x d S hS hAb anchor outA

def outgoingHodge :=
  P053PositiveFlatHodge.hodge x d S hS hAb anchor OutgoingNativeProductModel outC outCover outG

theorem outgoing_target_genuine (ib : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : NativeE 4)
    (hz : z ∈ (outA).domain ((ib.1,a),ib.2)) (v : NativeE 12) :
    (outgoingHodge x d n hn S hS hAb anchor D).star ((ib.1,a),ib.2) z
      (outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ib a z v).2 =
      (outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ib a z v).2 := by
  unfold outgoingHodge
  rw [P053PositiveFlatHodge.readback]
  exact outgoing_physicalTargetInverse_genuine x d n hn S hS hAb anchor D ib a z hz v

variable {ib : OutgoingChartIndex x d n hn × Bool} {a : ℝ} {K : Set (NativeE 4)}
  (c : NativeCutoff (P037ProductOriented.outgoingCylinderAtlas x d n hn) ((ib.1,a),ib.2) K)

def outgoingSource :=
  sourceReconstruct x d S hS hAb anchor OutgoingNativeProductModel outC outCover
    (outgoingCylinderLaws x d n hn) c
    (outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D ib a)
    (P053E28MetricFrames.physicalSourceInverse_smooth (A:=outA) outG outB std _)

def outgoingTarget :=
  targetReconstruct x d S hS hAb anchor OutgoingNativeProductModel outC outCover outG
    (outgoingCylinderLaws x d n hn) c
    (outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ib a)
    (P053E28MetricFrames.physicalTargetInverse_smooth (A:=outA) outG outB std _)
    (outgoing_target_genuine x d n hn S hS hAb anchor D ib a)

theorem outgoingSource_readback (f : SchwartzMap (NativeE 4) (NativeE 12)) :
    (outgoingSource x d n hn S hS hAb anchor D c f).val.val ((ib.1,a),ib.2) =
      P038NativePacket.average outA (fun _ => NativeOrdered 4 1 F)
        (nativeOrdered x d S hS hAb anchor outA 1).toNativeLinearTransport ((ib.1,a),ib.2)
        (fun z => c.value z • outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D ib a z (f z)) :=
  source_readback x d S hS hAb anchor OutgoingNativeProductModel outC outCover
    (outgoingCylinderLaws x d n hn) c
    (outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D ib a)
    (P053E28MetricFrames.physicalSourceInverse_smooth (A:=outA) outG outB std _) f

def outgoingTarget_readback (f : SchwartzMap (NativeE 4) (NativeE 12)) :=
  target_readback x d S hS hAb anchor OutgoingNativeProductModel outC outCover outG
    (outgoingCylinderLaws x d n hn) c
    (outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ib a)
    (P053E28MetricFrames.physicalTargetInverse_smooth (A:=outA) outG outB std _)
    (outgoing_target_genuine x d n hn S hS hAb anchor D ib a) f
end Outgoing
#print axioms incoming_target_genuine
#print axioms incomingSource_readback
#print axioms incomingTarget_readback
#print axioms outgoing_target_genuine
#print axioms outgoingSource_readback
#print axioms outgoingTarget_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductNativePackets
end
