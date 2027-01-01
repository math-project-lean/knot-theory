import P043CoreCapCylinderCutoffSupport
import P043CoreCapCylinderSignedTransport
import P043RotationCapCutoffDeck
import P039ActualSignedCapCarrier
import P043N01CylinderChannels


/-! Both actual outgoing cap/cylinder terms on the full original native
carriers and positive atlases, including all ramification-axis points. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderOutgoing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037NativeAtlas P037ActualNative
open P039FlatSignedSource P043RotationNativeCoordinates
open P043RotationPartialCopy P043RotationPhysicalCutoff

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn

local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C0" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "dcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "J" => OutgoingNativeProductModel
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "cbase" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS
local notation "hfZ" => P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS

abbrev CapCore (q : ℕ) : Type u := by
  letI := CS
  exact ↥(OrderedCore x d S hS hAb anchor (𝓡 4) C cv q)

abbrev CylinderCore (q : ℕ) : Type u :=
  OrderedCore x d S hS hAb anchor J D dcv q

theorem match_source : letI := CS; ∀p∈(F).source,fZ p=fN (F p) := by
  letI := CS
  intro p hp
  exact P043CoreCapCylinderSupport.Outgoing.f_match x d n S hn anchor B hS p
    (by simpa only [P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using hp)

theorem match_target : letI := CS; ∀p∈(F).target,fN p=fZ ((F).symm p) := by
  letI := CS
  intro p hp
  have h := match_source x d n S hn hS anchor B ((F).symm p) ((F).map_target hp)
  exact (h.trans (congrArg fN ((F).right_inv hp))).symm

theorem equivariant : letI := CS; ∀k p,p∈(F).source→F (cbase k p)=base k (F p) := by
  letI := CS
  intro k p hp
  exact P043RotationOutgoingCylinderPosting.equivariant x d n hn S anchor B hS k p
    (by simpa only [P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using hp)

theorem cylinder_f_signed (k : ZMod n) (p : OutgoingCylinder x d n) : fZ (cbase k p)=fZ p := by
  rw [outgoing_f_physical,outgoing_f_physical]
  exact congrArg (fCylinder x d n S hn anchor B true)
    (P043PhysicalCylinderProjection.Outgoing.projection_deck x d n hn k p)


def toCylinder (q : ℕ) : CapCore x d n S hn hS hAb anchor B q →ₗ[ℝ]
    CylinderCore x d n S hn hS hAb anchor q := by
  letI := CS
  exact pairedLinear x d S hS hAb anchor (𝓡 4) J C cv D dcv F fZ fN
    (outgoing_f_smooth x d n S hn anchor B hS) hfZ hfN (match_source x d n S hn hS anchor B)


def toCap (q : ℕ) : CylinderCore x d n S hn hS hAb anchor q →ₗ[ℝ]
    CapCore x d n S hn hS hAb anchor B q := by
  letI := CS
  exact pairedLinear x d S hS hAb anchor J (𝓡 4) D dcv C cv (F).symm fN fZ
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) hfN hfZ
    (match_target x d n S hn hS anchor B)

theorem toCylinder_read (q : ℕ) (s : CapCore x d n S hn hS hAb anchor B q) (j) (z : E4) :
    letI := CS
    (toCylinder x d n S hn hS hAb anchor B q s).val j z=
      family x d S hS hAb anchor (𝓡 4) J C cv D F s fZ j z := rfl

theorem toCap_read (q : ℕ) (s : CylinderCore x d n S hn hS hAb anchor q) (j) (z : E4) :
    letI := CS
    (toCap x d n S hn hS hAb anchor B q s).val j z=
      family x d S hS hAb anchor J (𝓡 4) D dcv C (F).symm s fN j z := rfl


def sourceToCylinder (delta mu : ℝ) :
    (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B delta).SourceCore →ₗ[ℝ]
    (P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B delta mu).SourceCore :=
  toCylinder x d n S hn hS hAb anchor B 1


def sourceToCap (delta mu : ℝ) :
    (P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B delta mu).SourceCore →ₗ[ℝ]
    (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B delta).SourceCore :=
  toCap x d n S hn hS hAb anchor B 1

variable (D26 : GG26Data x d S hS hAb anchor)

theorem toCylinder_signed (q : ℕ) (s : CapCore x d n S hn hS hAb anchor B q)
    (hs : letI := CS; OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base s) :
    OrderedSigned x d S hS hAb anchor D26 J D dcv cbase
      (toCylinder x d n S hn hS hAb anchor B q s) := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedCore_signed x d S hS hAb anchor D26
    (𝓡 4) J C cv D dcv F base cbase
    (P043RotationOutgoingCylinderPosting.source_deck x d n hn S anchor B hS)
    (equivariant x d n S hn hS anchor B) fZ fN
    (outgoing_f_smooth x d n S hn anchor B hS) hfZ hfN (match_source x d n S hn hS anchor B)
    (cylinder_f_signed x d n S hn anchor B) s hs

theorem toCap_signed (q : ℕ) (s : CylinderCore x d n S hn hS hAb anchor q)
    (hs : OrderedSigned x d S hS hAb anchor D26 J D dcv cbase s) :
    letI := CS
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
      (toCap x d n S hn hS hAb anchor B q s) := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedCore_signed x d S hS hAb anchor D26
    J (𝓡 4) D dcv C cv (F).symm cbase base
    (P043CoreCapCylinderSupport.Outgoing.target_deck x d n S hn anchor B hS)
    (P043CoreCapCylinderSignedTransport.symm_equivariant (𝓡 4) J F base cbase
      (P043RotationOutgoingCylinderPosting.source_deck x d n hn S anchor B hS)
      (equivariant x d n S hn hS anchor B)) fN fZ
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) hfN hfZ
    (match_target x d n S hn hS anchor B)
    (P043RotationCapCutoffDeck.Outgoing.f_signed x d n S hn anchor B hS) s hs

abbrev SignedCylinderCore : Type u :=
  SignedCore x d S hS hAb anchor D26 J D dcv cbase


def signedToCylinder : P039ActualSignedCapSource.Outgoing.Core x d n hn S hS hAb anchor B D26 →ₗ[ℝ]
    SignedCylinderCore x d n S hn hS hAb anchor D26 := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedSignedLinear x d S hS hAb anchor D26
    (𝓡 4) J C cv D dcv F base cbase
    (P043RotationOutgoingCylinderPosting.source_deck x d n hn S anchor B hS)
    (equivariant x d n S hn hS anchor B) fZ fN
    (outgoing_f_smooth x d n S hn anchor B hS) hfZ hfN (match_source x d n S hn hS anchor B)
    (cylinder_f_signed x d n S hn anchor B)


def signedToCap : SignedCylinderCore x d n S hn hS hAb anchor D26 →ₗ[ℝ]
    P039ActualSignedCapSource.Outgoing.Core x d n hn S hS hAb anchor B D26 := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedSignedLinear x d S hS hAb anchor D26
    J (𝓡 4) D dcv C cv (F).symm cbase base
    (P043CoreCapCylinderSupport.Outgoing.target_deck x d n S hn anchor B hS)
    (P043CoreCapCylinderSignedTransport.symm_equivariant (𝓡 4) J F base cbase
      (P043RotationOutgoingCylinderPosting.source_deck x d n hn S anchor B hS)
      (equivariant x d n S hn hS anchor B)) fN fZ
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) hfN hfZ
    (match_target x d n S hn hS anchor B)
    (P043RotationCapCutoffDeck.Outgoing.f_signed x d n S hn anchor B hS)

#print axioms sourceToCylinder
#print axioms sourceToCap
#print axioms signedToCylinder
#print axioms signedToCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderOutgoing
