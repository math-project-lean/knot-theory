import P043RotationRefinementEnergy
import P053E29OriginalPhysicalCylinderMetric

/-! The actual incoming and outgoing product-cylinder quotient cores keep
the original positive native charts, metric and every covariant slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCylinderRefinementEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative NativeFiniteJets P039FlatSignedSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

namespace Incoming
open P043IncomingCylinderAtlas P043PhysicalCylinderProjection.Incoming
local notation "C" => oldCharts
local notation "cov" => oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "h0" => action_zero n
local notation "hadd" => action_add n
local notation "htype" => orbit_type n
local notation "Cs" => charts n
local notation "D" => coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g0" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "g1" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "A0" => P037NativeAtlas.ofDiffeomorphicCover SphereTimeModel C cov
local notation "A1" => atlas n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "R0" => coefficients x d S hS hAb anchor A0 g0
local notation "R1" => coefficients x d S hS hAb anchor A1 g1

abbrev QuotientCore (q : ℕ) :=
  P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 SphereTimeModel Cs G D q

def oldCore {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q) :=
  P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26
    SphereTimeModel C cov G h0 hadd htype D s

theorem jet_read {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q)
    (a : ℕ) (p : ChartIndex) (z : NativeE 4) (hz : z∈(Cs p).target) :
    orderedCovariantTensorJet R1 s a p z =
      orderedCovariantTensorJet R0 (oldCore x d n hn S hS hAb anchor B D26 s) a p.1 z :=
  P043RotationRefinementEnergy.jet_read x d S hS hAb anchor D26
    SphereTimeModel C cov G h0 hadd htype D g0 g1 (fun _ _=>rfl) s a p z hz

theorem energy_read {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q)
    (a : ℕ) (p : ChartIndex) (z : NativeE 4) (hz : z∈(Cs p).target) :
    nativeJetEnergy R1 g1 s a p z =
      nativeJetEnergy R0 g0 (oldCore x d n hn S hS hAb anchor B D26 s) a p.1 z :=
  P043RotationRefinementEnergy.energy_read x d S hS hAb anchor D26
    SphereTimeModel C cov G h0 hadd htype D g0 g1 (fun _ _=>rfl) s a p z hz
end Incoming

namespace Outgoing
open P043OutgoingCylinderAtlas P043PhysicalCylinderProjection.Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "C" => oldCharts x d n hn
local notation "cov" => oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "h0" => action_zero x d n hn
local notation "hadd" => action_add x d n hn
local notation "htype" => orbit_type x d n hn
local notation "Cs" => charts x d n hn
local notation "D" => coverData x d n hn S hS anchor B
local notation "g0" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "g1" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor B
local notation "A0" => P037NativeAtlas.ofDiffeomorphicCover OutgoingNativeProductModel C cov
local notation "A1" => atlas x d n hn S hS anchor B
local notation "R0" => coefficients x d S hS hAb anchor A0 g0
local notation "R1" => coefficients x d S hS hAb anchor A1 g1

abbrev QuotientCore (q : ℕ) :=
  P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 OutgoingNativeProductModel Cs G D q

def oldCore {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q) :=
  P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26
    OutgoingNativeProductModel C cov G h0 hadd htype D s

theorem jet_read {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q)
    (a : ℕ) (p : ChartIndex x d n hn) (z : NativeE 4) (hz : z∈(Cs p).target) :
    orderedCovariantTensorJet R1 s a p z =
      orderedCovariantTensorJet R0 (oldCore x d n hn S hS hAb anchor B D26 s) a p.1 z :=
  P043RotationRefinementEnergy.jet_read x d S hS hAb anchor D26
    OutgoingNativeProductModel C cov G h0 hadd htype D g0 g1 (fun _ _=>rfl) s a p z hz

theorem energy_read {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q)
    (a : ℕ) (p : ChartIndex x d n hn) (z : NativeE 4) (hz : z∈(Cs p).target) :
    nativeJetEnergy R1 g1 s a p z =
      nativeJetEnergy R0 g0 (oldCore x d n hn S hS hAb anchor B D26 s) a p.1 z :=
  P043RotationRefinementEnergy.energy_read x d S hS hAb anchor D26
    OutgoingNativeProductModel C cov G h0 hadd htype D g0 g1 (fun _ _=>rfl) s a p z hz
end Outgoing

#print axioms Incoming.energy_read
#print axioms Outgoing.energy_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCylinderRefinementEnergy
end
