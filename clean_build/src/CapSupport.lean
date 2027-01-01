import AlignedCharts
import PartialZero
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

def runLinear {A B : Type*} {_a : AddCommMonoid A} {_b : AddCommMonoid B} {_c : Module ℝ A} {_d : Module ℝ B}
    (f : A →ₗ[ℝ] B) (v : A) := f v

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => SphereTimeModel
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "Ix" => P043IncomingCylinderAtlas.ChartIndex
local notation "act" => incomingCylinderFiniteDiffeomorph n
local notation "az" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "aa" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ao" => P043PhysicalCylinderProjection.Incoming.orbit_type n


local notation "CS" => P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "N₀" => P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "NC" => P037OrientedGeometry.charts (𝓡 4) N₀ cal
local notation "ncv" => P037OrientedGeometry.charts_cover (𝓡 4) N₀ cal
  (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)

local notation "post" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor G
local notation "fn" => P043RotationIncomingCapCutoff.f x d n S hn anchor G
local notation "fz" => P043RotationPhysicalCutoff.fIncoming x d n S hn anchor G
local notation "Zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "toN" => P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor G
local notation "toZ" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor G
local notation "M₀" => 2 + 2 * G.gamma / 3
local notation "Zq" => P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor
local notation "Nq" => P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor G
local notation "OIx" => ((IncomingChartIndex × ℝ) × Bool)
local notation "QZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26
local notation "data" => P043IncomingCylinderAtlas.coverData n x d G.gamma G.gamma_pos G.gamma_lt_width.le

theorem copy_to_high (q : ℕ) (s : (Nq) q) (i : OIx) (z : NativeE 4)
    (hz : z ∈ ((oldC) i).target) (ht : (M₀) ≤ (((oldC) i).symm z).2) :
    (runLinear ((toZ) q) s).val i z = 0 := by
  letI := CS
  have h := (P043RotationPhysicalCutoff.incoming_upper x d n S hn anchor G _ ht).1
  k036_done copy_off x d S hS hAb anchor (𝓡 4) (I₀) (NC) (ncv) (oldC) (post) s (fz) i z hz h

theorem copy_from_high (q : ℕ) (s : (Zq) q)
    (hs : ∀ i z, z ∈ ((oldC) i).target → (((oldC) i).symm z).2 ≤ (M₀) → s.val i z = 0) :
    letI := CS
    runLinear ((toN) q) s = (0 : OrderedCore x d S hS hAb anchor (𝓡 4) (NC) (ncv) q) := by
  letI := CS
  have ho (i : OIx) (z : NativeE 4) (hz : z ∈ ((oldC) i).target)
      (hp : (fz) (((oldC) i).symm z) ≠ 0) : s.val i z = 0 := by
    apply hs i z hz
    exact le_of_not_gt (fun h => hp (P043RotationPhysicalCutoff.incoming_upper
      x d n S hn anchor G _ h.le).1)
  apply NativeCompactCore.ext_on
  intro j z hz
  have hs' := P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor G
  have hm := P043CoreCapCylinderIncoming.match_target x d n S hn anchor G
  k036_done copy_null x d S hS hAb anchor (I₀) (𝓡 4) (oldC) (Zcv) (NC) (post).symm
    s (fn) (fz) hs' hm ho j z hz

theorem old_read (q : ℕ) (s : (QZ) q) (i : Ix) (z : NativeE 4) (hi : z ∈ ((newC) i).target) :
    ((back) s).val i.1 z = s.val i z := by
  k036_done P043RotationRefinementEnergy.oldCore_read x d S hS hAb anchor D26 (I₀) (oldC)
    (Zcv) (act) (az) (aa) (ao) (data) s i z hi

#print axioms copy_to_high
#print axioms copy_from_high
#print axioms old_read

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "Ix" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "act" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "az" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "aa" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ao" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn


local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : T2Space (GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor G
local notation "NC" => P043OutgoingPhysical.oldCharts x d n hn S anchor G hS
local notation "ncv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor G hS

local notation "post" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor G hS
local notation "fn" => P043RotationOutgoingCapCutoff.f x d n S hn anchor G hS
local notation "fz" => P043RotationPhysicalCutoff.fOutgoing x d n S hn anchor G
local notation "Zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "toN" => P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor G
local notation "toZ" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor G
local notation "M₀" => 2 + 2 * G.gamma / 3
local notation "Zq" => P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor
local notation "Nq" => P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor G
local notation "OIx" => ((OutgoingChartIndex x d n hn × ℝ) × Bool)
local notation "QZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26
local notation "data" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor G

theorem copy_to_high (q : ℕ) (s : (Nq) q) (i : OIx) (z : NativeE 4)
    (hz : z ∈ ((oldC) i).target) (ht : (M₀) ≤ (((oldC) i).symm z).2) :
    (runLinear ((toZ) q) s).val i z = 0 := by
  letI := CS
  have h := (P043RotationPhysicalCutoff.outgoing_upper x d n S hn anchor G _ ht).1
  k036_done copy_off x d S hS hAb anchor (𝓡 4) (I₀) (NC) (ncv) (oldC) (post) s (fz) i z hz h

theorem copy_from_high (q : ℕ) (s : (Zq) q)
    (hs : ∀ i z, z ∈ ((oldC) i).target → (((oldC) i).symm z).2 ≤ (M₀) → s.val i z = 0) :
    letI := CS
    runLinear ((toN) q) s = (0 : OrderedCore x d S hS hAb anchor (𝓡 4) (NC) (ncv) q) := by
  letI := CS
  have ho (i : OIx) (z : NativeE 4) (hz : z ∈ ((oldC) i).target)
      (hp : (fz) (((oldC) i).symm z) ≠ 0) : s.val i z = 0 := by
    apply hs i z hz
    exact le_of_not_gt (fun h => hp (P043RotationPhysicalCutoff.outgoing_upper
      x d n S hn anchor G _ h.le).1)
  apply NativeCompactCore.ext_on
  intro j z hz
  have hs' := P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor G hS
  have hm := P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor G
  k036_done copy_null x d S hS hAb anchor (I₀) (𝓡 4) (oldC) (Zcv) (NC) (post).symm
    s (fn) (fz) hs' hm ho j z hz

theorem old_read (q : ℕ) (s : (QZ) q) (i : Ix) (z : NativeE 4) (hi : z ∈ ((newC) i).target) :
    ((back) s).val i.1 z = s.val i z := by
  k036_done P043RotationRefinementEnergy.oldCore_read x d S hS hAb anchor D26 (I₀) (oldC)
    (Zcv) (act) (az) (aa) (ao) (data) s i z hi

#print axioms copy_to_high
#print axioms copy_from_high
#print axioms old_read

end Outgoing
end Knot036.Atlas
end
