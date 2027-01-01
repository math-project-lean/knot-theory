import AlignedCore
import CylinderTailValues
import K036OutgoingMixed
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

theorem by_inclusion {X Y Z : Type*} {_x : AddCommMonoid X} {_mx : Module ℝ X} {_y : AddCommMonoid Y} {_my : Module ℝ Y}
    {_z : AddCommMonoid Z} {_mz : Module ℝ Z} (e : X ≃ₗ[ℝ] Y) (m : X →ₗ[ℝ] Z) (b : Y)
    (hi : Function.Injective m) (h : m (e.symm b) = 0) : b = 0 := by
  apply e.symm.injective
  apply hi
  rw [h,map_zero,map_zero]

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
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local notation "CS" => P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "N₀" => P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "NC" => P037OrientedGeometry.charts (𝓡 4) N₀ cal
local notation "ncv" => P037OrientedGeometry.charts_cover (𝓡 4) N₀ cal
  (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
local notation "base" => shortFiniteDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le n

local notation "cap" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "M₀" => 2 + 2 * G.gamma / 3
local notation "OIx" => ((IncomingChartIndex × ℝ) × Bool)
local notation "QZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26

local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "EN" => P043CoreCapCylinderPhysicalSource.Incoming.capEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "IN" => signedInclusion x d S hS hAb anchor D26 (𝓡 4) (NC) (ncv) (base)
local notation "Ij" => P043CoreCapCylinderSignedTransport.signedInclusion_injective x d S hS hAb
  anchor D26 (𝓡 4) (NC) (ncv) (base)

theorem lifted_high (q : ℕ) (s : (QZ) q)
    (h : ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target → stamp i z ≤ (M₀) →
      s.val i z = 0) :
    ∀ (i : OIx) (z : NativeE 4), z ∈ ((oldC) i).target → (((oldC) i).symm z).2 ≤ (M₀) →
      ((back) s).val i z = 0 := by
  intro i z hz ht
  let j := pointIndex (I₀) (oldC) i z hz
  have hj := pointIndex_target (I₀) (oldC) (act) (az) (aa) (ao) i z hz
  k036_done (old_read x d n hn S hS hAb anchor G D26 q s j z hj).trans (h j z hj ht)

theorem source_zero (s : (C).SourceCore)
    (h : ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target → stamp i z ≤ (M₀) →
      s.val i z = 0) :
    runLinear (TC) s = (0 : (cap).SourceCore) := by
  letI := CS
  have ht := lifted_high x d n hn S hS hAb anchor G D26 1 s h
  have hz := copy_from_high x d n hn S hS hAb anchor G 1 ((back) s) ht
  have he := P043GlobalCapCylinderPhysicalReadback.Incoming.cap_lift x d n hn S hS hAb anchor G D26 δ (-δ) (runLinear (TC) s)
  have hf := P043GlobalCapCylinderPhysicalReadback.Incoming.inverse_old x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ) s
  k036_bind (by_inclusion (EN) (IN)) from_slots [(runLinear (TC) s),(Ij),he.trans (hf.trans hz)]

#print axioms lifted_high
#print axioms source_zero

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
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : T2Space (GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor G
local notation "NC" => P043OutgoingPhysical.oldCharts x d n hn S anchor G hS
local notation "ncv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor G hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn G

local notation "cap" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "M₀" => 2 + 2 * G.gamma / 3
local notation "OIx" => ((OutgoingChartIndex x d n hn × ℝ) × Bool)
local notation "QZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26

local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "EN" => P043CoreCapCylinderPhysicalSource.Outgoing.capEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "IN" => signedInclusion x d S hS hAb anchor D26 (𝓡 4) (NC) (ncv) (base)
local notation "Ij" => P043CoreCapCylinderSignedTransport.signedInclusion_injective x d S hS hAb
  anchor D26 (𝓡 4) (NC) (ncv) (base)

theorem lifted_high (q : ℕ) (s : (QZ) q)
    (h : ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target → stamp x d n hn i z ≤ (M₀) →
      s.val i z = 0) :
    ∀ (i : OIx) (z : NativeE 4), z ∈ ((oldC) i).target → (((oldC) i).symm z).2 ≤ (M₀) →
      ((back) s).val i z = 0 := by
  intro i z hz ht
  let j := pointIndex (I₀) (oldC) i z hz
  have hj := pointIndex_target (I₀) (oldC) (act) (az) (aa) (ao) i z hz
  k036_done (old_read x d n hn S hS hAb anchor G D26 q s j z hj).trans (h j z hj ht)

theorem source_zero (s : (C).SourceCore)
    (h : ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target → stamp x d n hn i z ≤ (M₀) →
      s.val i z = 0) :
    runLinear (TC) s = (0 : (cap).SourceCore) := by
  letI := CS
  have ht := lifted_high x d n hn S hS hAb anchor G D26 1 s h
  have hz := copy_from_high x d n hn S hS hAb anchor G 1 ((back) s) ht
  have he := P043GlobalCapCylinderPhysicalReadback.Outgoing.cap_lift x d n hn S hS hAb anchor G D26 δ (-δ) (runLinear (TC) s)
  have hf := P043GlobalCapCylinderPhysicalReadback.Outgoing.inverse_old x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ) s
  k036_bind (by_inclusion (EN) (IN)) from_slots [(runLinear (TC) s),(Ij),he.trans (hf.trans hz)]

#print axioms lifted_high
#print axioms source_zero

end Outgoing
end Knot036.Atlas
end
