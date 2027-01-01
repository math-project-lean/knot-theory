import P043GlobalChannelEnergyAssembly
import P043GlobalFullBaseCoreEquality

set_option maxErrors 1 -- original first-actual-error policy

/-! Preserved helper: P043GlobalCylinderOrderedEnergy. -/
section P043GlobalChannelEnergyAssemblyPart5


/-! Exact source norms and genuine target energy on both unchanged whole
physical cylinders. The old positive chart refinement is only used to read
the already fixed physical graph norm through its original measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCylinderOrderedEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG26CanonicalFibre Geometry.GG41Product
open P037OriginalFlat P037ActualNative NativeFiniteJets P039FlatSignedSource
open P043ChannelMeasureTransport P043NativeEnergyIntegration P043GlobalChannelEnergy
open P043GlobalOrderedChannelEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (delta mu : ℝ) (m : ℕ)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

namespace Incoming
open P043RotationCylinderRefinementEnergy.Incoming

local notation "N" => IncomingCylinder
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 delta mu
local notation "O" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B delta mu
local notation "nu" => P043N01CylinderChannels.Incoming.physicalNativeMeasure x d n hn S hS
local notation "pi" => P043PhysicalCylinderProjection.Incoming.projection n

p043_channel_observe "cp458_incoming_energy_read"
theorem energy_read {r : ℕ} (s : P043GlobalOrderedChannelEnergy.Core Q r) (p : N) :
    energy Q r m s (pi p)=
      energy O r m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
  obtain ⟨i,hi⟩ := (D).chart_cover p
  let z := Cs i p
  have hz : z∈(Cs i).target := (Cs i).map_source hi
  have hp : (Cs i).symm z=p := (Cs i).left_inv hi
  have hpo : (C i.1).symm z=p := hp
  have hzo : z∈(C i.1).target :=
    P043QuotientAtlasAllRefinement.charts_target_subset SphereTimeModel C
      (incomingCylinderFiniteDiffeomorph n)
      (P043PhysicalCylinderProjection.Incoming.action_zero n)
      (P043PhysicalCylinderProjection.Incoming.action_add n)
      (P043PhysicalCylinderProjection.Incoming.orbit_type n) i hz
  calc
    _ = nativeJetEnergy (Q).connection (Q).metric s m i z := by
      have h := P043GlobalOrderedChannelEnergy.energy_read Q r m s i z hz
      change energy Q r m s (pi ((Cs i).symm z))=_ at h
      rwa [hp] at h
    _ = nativeJetEnergy Conn g (oldCore x d n hn S hS hAb anchor B D26 s) m i.1 z :=
      P043RotationCylinderRefinementEnergy.Incoming.energy_read x d n hn S hS hAb anchor B D26 s m i z hz
    _ = _ := by
      have h := P043GlobalOrderedChannelEnergy.energy_read O r m (oldCore x d n hn S hS hAb anchor B D26 s) i.1 z hzo
      change energy O r m (oldCore x d n hn S hS hAb anchor B D26 s)
        ((C i.1).symm z)=_ at h
      rw [hpo] at h
      exact h.symm

end Incoming

namespace Outgoing
open P043RotationCylinderRefinementEnergy.Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local notation "N" => OutgoingCylinder x d n
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 delta mu
local notation "O" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B delta mu
local notation "nu" => P043N01CylinderChannels.Outgoing.physicalNativeMeasure x d n hn S anchor B
local notation "pi" => P043PhysicalCylinderProjection.Outgoing.projection x d n

p043_channel_observe "cp458_outgoing_energy_read"
theorem energy_read {r : ℕ} (s : P043GlobalOrderedChannelEnergy.Core Q r) (p : N) :
    energy Q r m s (pi p)=
      energy O r m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
  obtain ⟨i,hi⟩ := (D).chart_cover p
  let z := Cs i p
  have hz : z∈(Cs i).target := (Cs i).map_source hi
  have hp : (Cs i).symm z=p := (Cs i).left_inv hi
  have hpo : (C i.1).symm z=p := hp
  have hzo : z∈(C i.1).target :=
    P043QuotientAtlasAllRefinement.charts_target_subset OutgoingNativeProductModel C
      (outgoingCylinderFiniteDiffeomorph x d n hn)
      (P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn)
      (P043PhysicalCylinderProjection.Outgoing.action_add x d n hn)
      (P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn) i hz
  calc
    _ = nativeJetEnergy (Q).connection (Q).metric s m i z := by
      have h := P043GlobalOrderedChannelEnergy.energy_read Q r m s i z hz
      change energy Q r m s (pi ((Cs i).symm z))=_ at h
      rwa [hp] at h
    _ = nativeJetEnergy Conn g (oldCore x d n hn S hS hAb anchor B D26 s) m i.1 z :=
      P043RotationCylinderRefinementEnergy.Outgoing.energy_read x d n hn S hS hAb anchor B D26 s m i z hz
    _ = _ := by
      have h := P043GlobalOrderedChannelEnergy.energy_read O r m (oldCore x d n hn S hS hAb anchor B D26 s) i.1 z hzo
      change energy O r m (oldCore x d n hn S hS hAb anchor B D26 s)
        ((C i.1).symm z)=_ at h
      rw [hpo] at h
      exact h.symm

end Outgoing

#print axioms Incoming.energy_read
#print axioms Outgoing.energy_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCylinderOrderedEnergy

end
end P043GlobalChannelEnergyAssemblyPart5

/-! Preserved helper: P043GlobalIncomingOrderedEnergy. -/
section P043GlobalChannelEnergyAssemblyPart6


/-! The original incoming physical graph norm, read in the actual old
positive calibrated charts for every local energy calculation. The integral uses
the preserved degree-normalized native physical measure and its exact
pushforward. The sign refinement is accounted for by its proved intrinsic metric equality. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOrderedEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037IncomingAuxiliary P037IncomingGeometry
open P043RotationIncomingEnergy NativeFiniteJets P039FlatSignedSource
open P043GlobalOrderedChannelEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (delta mu : ℝ) (m : ℕ)
local notation "N" => ActualIncomingNativeCap x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cov0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cov" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cov0
local notation "g" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "A" => P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cov
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "Q" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 delta mu
local notation "O" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor B delta mu
local notation "nu" => P039ActualCapMeasure.Incoming.physicalNativeMeasure x d n hn S hS
local notation "pi" => physicalProjection x d n

p043_channel_observe "cp458_incoming_physical_read"
set_option backward.isDefEq.respectTransparency true in
theorem physical_read (r : ℕ) (s : Core Q r) (p : N) : letI := CS;
    energy Q r m s (pi p)=energy O r m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
  letI := CS
  obtain ⟨i,hi⟩ := cov p
  let z := C i p
  have hz : z∈(C i).target := (C i).map_source hi
  have hp : (C i).symm z=p := (C i).left_inv hi
  have hq : pi p=(Q).atlas.projection () (radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le p) := rfl
  have hpoint := congrArg (energy Q r m s) hq
  have hphysical := energy_read Q r m s ()
    (radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le p) (mem_univ _)
  have H := original_energy x d n hn S hS hAb anchor B D26 s m i z hz
  rw [hp] at H
  have ho := energy_read O r m (oldCore x d n hn S hS hAb anchor B D26 s) i z hz
  change energy O r m (oldCore x d n hn S hS hAb anchor B D26 s) ((C i).symm z)=_ at ho
  rw [hp] at ho
  exact hpoint.trans (hphysical.trans (H.trans ho.symm))

#print axioms physical_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOrderedEnergy

end
end P043GlobalChannelEnergyAssemblyPart6
