import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import K036OutgoingMixed
import NativePack
import ReverseMatched
import CylinderRanks
import CapSupport

/-! Order-independent slot readback of the original cap-to-cylinder copy. -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 9600
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy NativeFiniteJets
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C₀ cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "J" => SphereTimeModel
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "fZ" => P043RotationPhysicalCutoff.fIncoming x d n S hn anchor B
local notation "scatter" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) J C D F i j


/-- Read every slot of the incoming copy in the original matched chart maps. -/
theorem scatter_read (q : ℕ)
    (s : P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor B q) :
    letI := CS
    ∀ (i : (P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le).Chart) (j : (IncomingChartIndex × ℝ) × Bool) (z : E4),
      z ∈ (cylinderToCap[i,j]).source → ∀ v : Fin q → E4,
        (runLinear (scatter q) s).val j z v =
          fZ ((D j).symm z) • s.val i (cylinderToCap[i,j] z)
            (fun a => fderiv ℝ (cylinderToCap[i,j]) z (v a)) := by
  letI := CS
  intro i j z hz v
  have hFamily := P043RotationPartialCopy.family_read x d S hS hAb anchor
    (𝓡 4) J C cv D F s fZ j z hz.1
  have hChart := P043RotationPartialCopy.localField_chart x d S hS hAb anchor
    (𝓡 4) J C cv D F s fZ i j z hz v
  have hEval := congrArg (fun L : NativeOrdered 4 q Col => L v) hFamily
  k036_done hEval.trans hChart

#print axioms scatter_read

end Incoming

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn

local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C₀" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C₀ cal
  (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "J" => OutgoingNativeProductModel
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "fZ" => P043RotationPhysicalCutoff.fOutgoing x d n S hn anchor B
local notation "scatter" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) J C D F i j


/-- Read every slot of the outgoing copy in the original matched chart maps. -/
theorem scatter_read (q : ℕ)
    (s : P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor B q) :
    letI := CS
    ∀ (i : (P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS).Chart) (j : (OutgoingChartIndex x d n hn × ℝ) × Bool) (z : E4),
      z ∈ (cylinderToCap[i,j]).source → ∀ v : Fin q → E4,
        (runLinear (scatter q) s).val j z v =
          fZ ((D j).symm z) • s.val i (cylinderToCap[i,j] z)
            (fun a => fderiv ℝ (cylinderToCap[i,j]) z (v a)) := by
  letI := CS
  intro i j z hz v
  have hFamily := P043RotationPartialCopy.family_read x d S hS hAb anchor
    (𝓡 4) J C cv D F s fZ j z hz.1
  have hChart := P043RotationPartialCopy.localField_chart x d S hS hAb anchor
    (𝓡 4) J C cv D F s fZ i j z hz v
  have hEval := congrArg (fun L : NativeOrdered 4 q Col => L v) hFamily
  k036_done hEval.trans hChart

#print axioms scatter_read

end Outgoing


end Knot036.Back
end
