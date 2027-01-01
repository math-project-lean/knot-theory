import P043CoreCapCylinderCutoffSupport
import P043CoreCapCylinderSignedTransport
import P043RotationCapCutoffDeck
import P039ActualSignedCapCarrier
import P043N01CylinderChannels


/-! The actual incoming cap/cylinder terms on the unchanged original
positive atlases. All compact supports and finite signed equations are
proved before the terms enter the original source-core types. -/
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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderIncoming
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037OriginalFlat P037NativeAtlas P037ActualNative P037IncomingAuxiliary
open P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open P043RotationPartialCopy P043RotationPhysicalCutoff

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "dcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "cbase" => incomingCylinderFiniteDiffeomorph n
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B
local notation "hfZ" => P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B

abbrev CapCore (q : ℕ) : Type u := by
  letI := CS
  exact ↥(OrderedCore x d S hS hAb anchor (𝓡 4) C cv q)

abbrev CylinderCore (q : ℕ) : Type u :=
  OrderedCore x d S hS hAb anchor SphereTimeModel D dcv q

theorem match_source : letI := CS; ∀p∈(F).source,fZ p=fN (F p) := by
  letI := CS
  intro p hp
  exact P043CoreCapCylinderSupport.Incoming.f_match x d n S hn anchor B p
    (by simpa only [P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using hp)

theorem match_target : letI := CS; ∀p∈(F).target,fN p=fZ ((F).symm p) := by
  letI := CS
  intro p hp
  have h := match_source x d n S hn anchor B ((F).symm p) ((F).map_target hp)
  exact (h.trans (congrArg fN ((F).right_inv hp))).symm

theorem equivariant : letI := CS; ∀k p,p∈(F).source→F (cbase k p)=base k (F p) := by
  letI := CS
  intro k p hp
  exact P043RotationIncomingCylinderPosting.equivariant x d n S hn anchor B k p
    (by simpa only [P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using hp)

theorem cylinder_f_signed (k : ZMod n) (p : IncomingCylinder) : fZ (cbase k p)=fZ p := by
  rw [incoming_f_physical,incoming_f_physical]
  exact congrArg (fCylinder x d n S hn anchor B false)
    (P043PhysicalCylinderProjection.Incoming.projection_deck n k p)


def toCylinder (q : ℕ) : CapCore x d n S hn hS hAb anchor B q →ₗ[ℝ]
    CylinderCore x d n S hS hAb anchor q := by
  letI := CS
  exact pairedLinear x d S hS hAb anchor (𝓡 4) SphereTimeModel C cv D dcv F fZ fN
    (incoming_f_smooth x d n S hn anchor B) hfZ hfN (match_source x d n S hn anchor B)


def toCap (q : ℕ) : CylinderCore x d n S hS hAb anchor q →ₗ[ℝ]
    CapCore x d n S hn hS hAb anchor B q := by
  letI := CS
  exact pairedLinear x d S hS hAb anchor SphereTimeModel (𝓡 4) D dcv C cv (F).symm fN fZ
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) hfN hfZ
    (match_target x d n S hn anchor B)

theorem toCylinder_read (q : ℕ) (s : CapCore x d n S hn hS hAb anchor B q) (j) (z : E4) :
    letI := CS
    (toCylinder x d n S hn hS hAb anchor B q s).val j z=
      family x d S hS hAb anchor (𝓡 4) SphereTimeModel C cv D F s fZ j z := rfl

theorem toCap_read (q : ℕ) (s : CylinderCore x d n S hS hAb anchor q) (j) (z : E4) :
    letI := CS
    (toCap x d n S hn hS hAb anchor B q s).val j z=
      family x d S hS hAb anchor SphereTimeModel (𝓡 4) D dcv C (F).symm s fN j z := rfl


/-- These are the literal two original ambient SOURCE core types. -/

def sourceToCylinder (delta mu : ℝ) :
    (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B delta).SourceCore →ₗ[ℝ]
    (P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B delta mu).SourceCore :=
  toCylinder x d n S hn hS hAb anchor B 1


def sourceToCap (delta mu : ℝ) :
    (P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B delta mu).SourceCore →ₗ[ℝ]
    (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B delta).SourceCore :=
  toCap x d n S hn hS hAb anchor B 1

variable (D26 : GG26Data x d S hS hAb anchor)

theorem toCylinder_signed (q : ℕ) (s : CapCore x d n S hn hS hAb anchor B q)
    (hs : letI := CS; OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base s) :
    OrderedSigned x d S hS hAb anchor D26 SphereTimeModel D dcv cbase
      (toCylinder x d n S hn hS hAb anchor B q s) := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedCore_signed x d S hS hAb anchor D26
    (𝓡 4) SphereTimeModel C cv D dcv F base cbase
    (P043RotationIncomingCylinderPosting.source_deck x d n S hn anchor B)
    (equivariant x d n S hn anchor B) fZ fN
    (incoming_f_smooth x d n S hn anchor B) hfZ hfN (match_source x d n S hn anchor B)
    (cylinder_f_signed x d n S hn anchor B) s hs

theorem toCap_signed (q : ℕ) (s : CylinderCore x d n S hS hAb anchor q)
    (hs : OrderedSigned x d S hS hAb anchor D26 SphereTimeModel D dcv cbase s) :
    letI := CS
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
      (toCap x d n S hn hS hAb anchor B q s) := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedCore_signed x d S hS hAb anchor D26
    SphereTimeModel (𝓡 4) D dcv C cv (F).symm cbase base
    (P043CoreCapCylinderSupport.Incoming.target_deck x d n S hn anchor B)
    (P043CoreCapCylinderSignedTransport.symm_equivariant (𝓡 4) SphereTimeModel F base cbase
      (P043RotationIncomingCylinderPosting.source_deck x d n S hn anchor B)
      (equivariant x d n S hn anchor B)) fN fZ
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) hfN hfZ
    (match_target x d n S hn anchor B)
    (P043RotationCapCutoffDeck.Incoming.f_signed x d n S hn anchor B) s hs

abbrev SignedCylinderCore : Type u :=
  SignedCore x d S hS hAb anchor D26 SphereTimeModel D dcv cbase


def signedToCylinder : P039ActualSignedCapSource.Incoming.Core x d n hn S hS hAb anchor B D26 →ₗ[ℝ]
    SignedCylinderCore x d n S hS hAb anchor D26 := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedSignedLinear x d S hS hAb anchor D26
    (𝓡 4) SphereTimeModel C cv D dcv F base cbase
    (P043RotationIncomingCylinderPosting.source_deck x d n S hn anchor B)
    (equivariant x d n S hn anchor B) fZ fN
    (incoming_f_smooth x d n S hn anchor B) hfZ hfN (match_source x d n S hn anchor B)
    (cylinder_f_signed x d n S hn anchor B)


def signedToCap : SignedCylinderCore x d n S hS hAb anchor D26 →ₗ[ℝ]
    P039ActualSignedCapSource.Incoming.Core x d n hn S hS hAb anchor B D26 := by
  letI := CS
  exact P043CoreCapCylinderSignedTransport.pairedSignedLinear x d S hS hAb anchor D26
    SphereTimeModel (𝓡 4) D dcv C cv (F).symm cbase base
    (P043CoreCapCylinderSupport.Incoming.target_deck x d n S hn anchor B)
    (P043CoreCapCylinderSignedTransport.symm_equivariant (𝓡 4) SphereTimeModel F base cbase
      (P043RotationIncomingCylinderPosting.source_deck x d n S hn anchor B)
      (equivariant x d n S hn anchor B)) fN fZ
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) hfN hfZ
    (match_target x d n S hn anchor B)
    (P043RotationCapCutoffDeck.Incoming.f_signed x d n S hn anchor B)

#print axioms sourceToCylinder
#print axioms sourceToCap
#print axioms signedToCylinder
#print axioms signedToCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderIncoming
