import K036OutgoingMixed
import CylinderHodgeInverse
import CylinderRanks
import CapSupport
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
local notation "Col" => InitialFibre x d S hS hAb anchor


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

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => SphereTimeModel
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "oldA" => P037ProductOriented.incomingCylinderAtlas
local notation "act" => incomingCylinderFiniteDiffeomorph n
local notation "az" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "aa" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ao" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local notation "N₀" => P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "ncv" => P037OrientedGeometry.charts_cover (𝓡 4) N₀ cal
  (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)

local notation "OIx" => ((IncomingChartIndex × ℝ) × Bool)
local notation "back" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26

local notation "gZ" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)

theorem old_selfdual (s : (C).TargetCore) (i : OIx) (z : NativeE 4)
    (hi : z ∈ ((oldC) i).target) :
    ∃ a : NativeAlternating 4 2 (Col),
      ((back) ((TZ) s.2)).val i z = a.toContinuousMultilinearMap ∧
      calibratedHodge nativeBasis ((gZ).tensor i z) 1 a = a := by
  let j := pointIndex (I₀) (oldC) i z hi
  have hj := pointIndex_target (I₀) (oldC) (act) (az) (aa) (ao) i z hi
  have h := old_read x d n hn S hS hAb anchor G D26 2 ((TZ) s.2) j z hj
  have ha := s.2.property j z hj
  refine ⟨s.2.val.val j z,?_,?_⟩
  · k036_done h
  · have h₁ := P039ActualCapHodge.nativeData_actual x d S hS hAb anchor (oldA) (gZ) nativeBasis i z (s.2.val.val j z)
    k036_done h₁.symm.trans ha

#print axioms old_selfdual

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "oldA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "act" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "az" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "aa" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ao" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : T2Space (GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn

local notation "OIx" => ((OutgoingChartIndex x d n hn × ℝ) × Bool)
local notation "back" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26

local notation "gZ" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor G
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)

theorem old_selfdual (s : (C).TargetCore) (i : OIx) (z : NativeE 4)
    (hi : z ∈ ((oldC) i).target) :
    ∃ a : NativeAlternating 4 2 (Col),
      ((back) ((TZ) s.2)).val i z = a.toContinuousMultilinearMap ∧
      calibratedHodge nativeBasis ((gZ).tensor i z) 1 a = a := by
  let j := pointIndex (I₀) (oldC) i z hi
  have hj := pointIndex_target (I₀) (oldC) (act) (az) (aa) (ao) i z hi
  have h := old_read x d n hn S hS hAb anchor G D26 2 ((TZ) s.2) j z hj
  have ha := s.2.property j z hj
  refine ⟨s.2.val.val j z,?_,?_⟩
  · k036_done h
  · have h₁ := P039ActualCapHodge.nativeData_actual x d S hS hAb anchor (oldA) (gZ) nativeBasis i z (s.2.val.val j z)
    k036_done h₁.symm.trans ha

#print axioms old_selfdual

end Outgoing
end Knot036.Atlas
end
