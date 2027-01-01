import P043RotationRefinementEnergy
import P043OutgoingPhysicalChannel

/-! All orders of the actual outgoing quotient core are read in the
unchanged original oriented native chart. The metric equality is literal. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingRefinementEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative NativeFiniteJets P039FlatSignedSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "cs" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "h0" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "hadd" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "htype" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "g0" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "g1" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "A0" => P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov
local notation "A1" => P043OutgoingPhysical.atlas x d n hn S anchor B hS
local notation "R0" => coefficients x d S hS hAb anchor A0 g0
local notation "R1" => coefficients x d S hS hAb anchor A1 g1

abbrev QuotientCore (q : ℕ) :=
  letI := cs
  P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 (𝓡 4) Cs G D q

def oldCore {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q) :=
  letI := cs
  P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26
    (𝓡 4) C cov G h0 hadd htype D s

theorem jet_read {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q)
    (a : ℕ) (p : P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS) (z : NativeE 4) :
    letI := cs
    z∈(Cs p).target → orderedCovariantTensorJet R1 s a p z =
      orderedCovariantTensorJet R0 (oldCore x d n hn S hS hAb anchor B D26 s) a p.1 z := by
  letI := cs
  intro hz
  exact P043RotationRefinementEnergy.jet_read x d S hS hAb anchor D26
    (𝓡 4) C cov G h0 hadd htype D g0 g1 (fun _ _=>rfl) s a p z hz

theorem energy_read {q : ℕ} (s : QuotientCore x d n hn S hS hAb anchor B D26 q)
    (a : ℕ) (p : P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS) (z : NativeE 4) :
    letI := cs
    z∈(Cs p).target → nativeJetEnergy R1 g1 s a p z =
      nativeJetEnergy R0 g0 (oldCore x d n hn S hS hAb anchor B D26 s) a p.1 z := by
  letI := cs
  intro hz
  exact P043RotationRefinementEnergy.energy_read x d S hS hAb anchor D26
    (𝓡 4) C cov G h0 hadd htype D g0 g1 (fun _ _=>rfl) s a p z hz

#print axioms jet_read
#print axioms energy_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingRefinementEnergy
end
