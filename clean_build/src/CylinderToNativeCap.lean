import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P053N12OriginalCoreDefect
import CylinderRanks
import K036PhysicalMixed
import NativeTargetBack
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 300000
open P043CoreCapCylinderRefinementTarget Knot036.Atlas
namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cv0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cv0
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Dz" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "zg0" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "zg1" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "CN" => P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B
local notation "ZN" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26


variable (δ : ℝ)
local notation "NV" => CN δ
local notation "ZV" => ZN δ (-δ)
local notation "ZU" => ZP δ (-δ)
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26
local notation "oldT" => NativeTargetJets.alternatingCoreToOrdered (ZV).alternating2 ((ZV).ordered 2)
local notation "oldN" => NativeTargetJets.alternatingCoreToOrdered (NV).alternating2 ((NV).ordered 2)
local notation "gather" => P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B
local notation "J" => SphereTimeModel

def liftCylinder : (ZU).TargetCore →ₗ[ℝ] (ZV).TargetCore := by
  k036_done upTarget x d S hS hAb anchor D26 J Z zcv G h0 ha ht Dz zg0 zg1 (fun _ _ => rfl)

local notation "LZ" => liftCylinder x d n hn S hS hAb anchor B D26 δ

theorem lift_zero (s : (ZU).TargetCore) :
    ((LZ) s).1 = (oldZ) s.1 := rfl

theorem lift_two (s : (ZU).TargetCore) :
    (oldT) ((LZ) s).2.val = (oldZ) ((Zord) s.2) := by
  k036_done upTwo_inclusion x d S hS hAb anchor D26 J Z zcv G h0 ha ht Dz s.2.val

def nativeBack (s : (ZU).TargetCore) : (NV).TargetCore :=
  toCap x d n hn S hS hAb anchor B δ δ (-δ) ((LZ) s)

local notation "BackN" => nativeBack x d n hn S hS hAb anchor B D26 δ

theorem back_zero (s : (ZU).TargetCore) :
    ((BackN) s).1 = runLinear ((gather) 0) ((oldZ) s.1) := rfl

theorem back_two (s : (ZU).TargetCore) :
    (oldN) ((BackN) s).2.val =
      runLinear ((gather) 2) ((oldZ) ((Zord) s.2)) := by
  rw [← lift_two]
  k036_done ordered_two_read x d n hn S hS hAb anchor B δ δ (-δ) ((LZ) s)

theorem back_zero_signed (s : (ZU).TargetCore) :
    letI := CS
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base ((BackN) s).1 := by
  letI := CS
  k036_done P043CoreCapCylinderIncoming.toCap_signed x d n S hn hS hAb anchor B D26 0 ((oldZ) s.1)
    (Knot036.Atlas.Incoming.signed_old x d n hn S hS hAb anchor B D26 s.1)

theorem back_two_signed (s : (ZU).TargetCore) :
    letI := CS
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base ((oldN) ((BackN) s).2.val) := by
  letI := CS
  rw [back_two]
  k036_done P043CoreCapCylinderIncoming.toCap_signed x d n S hn hS hAb anchor B D26 2 ((oldZ) ((Zord) s.2))
    (Knot036.Atlas.Incoming.signed_old x d n hn S hS hAb anchor B D26 ((Zord) s.2))

#print axioms liftCylinder
#print axioms lift_zero
#print axioms lift_two
#print axioms nativeBack
#print axioms back_zero
#print axioms back_two
#print axioms back_zero_signed
#print axioms back_two_signed

end Incoming
namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ht" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Dz" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "zg0" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "zg1" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor B
local notation "CN" => P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B
local notation "ZN" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26


variable (δ : ℝ)
local notation "NV" => CN δ
local notation "ZV" => ZN δ (-δ)
local notation "ZU" => ZP δ (-δ)
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26
local notation "oldT" => NativeTargetJets.alternatingCoreToOrdered (ZV).alternating2 ((ZV).ordered 2)
local notation "oldN" => NativeTargetJets.alternatingCoreToOrdered (NV).alternating2 ((NV).ordered 2)
local notation "gather" => P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B
local notation "J" => OutgoingNativeProductModel

def liftCylinder : (ZU).TargetCore →ₗ[ℝ] (ZV).TargetCore := by
  k036_done upTarget x d S hS hAb anchor D26 J Z zcv G h0 ha ht Dz zg0 zg1 (fun _ _ => rfl)

local notation "LZ" => liftCylinder x d n hn S hS hAb anchor B D26 δ

theorem lift_zero (s : (ZU).TargetCore) :
    ((LZ) s).1 = (oldZ) s.1 := rfl

theorem lift_two (s : (ZU).TargetCore) :
    (oldT) ((LZ) s).2.val = (oldZ) ((Zord) s.2) := by
  k036_done upTwo_inclusion x d S hS hAb anchor D26 J Z zcv G h0 ha ht Dz s.2.val

def nativeBack (s : (ZU).TargetCore) : (NV).TargetCore :=
  toCap x d n hn S hS hAb anchor B δ δ (-δ) ((LZ) s)

local notation "BackN" => nativeBack x d n hn S hS hAb anchor B D26 δ

theorem back_zero (s : (ZU).TargetCore) :
    ((BackN) s).1 = runLinear ((gather) 0) ((oldZ) s.1) := rfl

theorem back_two (s : (ZU).TargetCore) :
    (oldN) ((BackN) s).2.val =
      runLinear ((gather) 2) ((oldZ) ((Zord) s.2)) := by
  rw [← lift_two]
  k036_done ordered_two_read x d n hn S hS hAb anchor B δ δ (-δ) ((LZ) s)

theorem back_zero_signed (s : (ZU).TargetCore) :
    letI := CS
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base ((BackN) s).1 := by
  letI := CS
  k036_done P043CoreCapCylinderOutgoing.toCap_signed x d n S hn hS hAb anchor B D26 0 ((oldZ) s.1)
    (Knot036.Atlas.Outgoing.signed_old x d n hn S hS hAb anchor B D26 s.1)

theorem back_two_signed (s : (ZU).TargetCore) :
    letI := CS
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base ((oldN) ((BackN) s).2.val) := by
  letI := CS
  rw [back_two]
  k036_done P043CoreCapCylinderOutgoing.toCap_signed x d n S hn hS hAb anchor B D26 2 ((oldZ) ((Zord) s.2))
    (Knot036.Atlas.Outgoing.signed_old x d n hn S hS hAb anchor B D26 ((Zord) s.2))

#print axioms liftCylinder
#print axioms lift_zero
#print axioms lift_two
#print axioms nativeBack
#print axioms back_zero
#print axioms back_two
#print axioms back_zero_signed
#print axioms back_two_signed

end Outgoing
end Knot036.Back
end
