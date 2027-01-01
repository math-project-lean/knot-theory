import P043N01CapWeights
import P043RetainedCovariantEnergy
import P043NativeMultiplierEnergy
import P053E29OriginalQuotientCoefficients
import P043GlobalAddedChartData
import P043RotationIncomingSourceMetric
import P043GlobalMetricGerm
import P043CovariantLocalNaturality
import P043RotationQuotientCore
import P043InitialFibreInstances
import P043RotationOutgoingRefinementEnergy
import P043GlobalOrderedChannelEnergy
import P043GlobalAddedChartReadback
import P043RotationCompactFullData
import P043RotationCanonicalSourceReadbacks
import P043GlobalCylinderEnergy
import P043RotationIncomingEnergy
import P043GlobalChannelJetsPrefixAssembly

set_option maxErrors 1 -- P043_REPORT_FIRST_ACTUAL_ERROR

/-! Preserved helper: P043GlobalOutgoingOrderedEnergy. -/
section P043GlobalChannelEnergyAssemblyPart3


/-! All-rank outgoing physical energy in its unchanged positive native
cap charts. The already proved refinement transports every finite jet. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Set Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOrderedEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative NativeFiniteJets P039FlatSignedSource
open P043RotationOutgoingRefinementEnergy P043GlobalOrderedChannelEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (delta mu : ℝ)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space X := outgoingAuxiliary_hausdorff x d
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "Q" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 delta mu
local notation "O" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor B delta mu
local notation "pi" => outgoingNativeToPhysical x d n hn

theorem physical_read (r m : ℕ) (s : Core Q r) (p : N) :
    letI := CS
    energy Q r m s (pi p)=energy O r m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
  letI := CS
  obtain ⟨i,hi⟩ := (D).chart_cover p
  let z := Cs i p
  have hz : z∈(Cs i).target := (Cs i).map_source hi
  have hp : (Cs i).symm z=p := (Cs i).left_inv hi
  have hpo : (C i.1).symm z=p := hp
  have hzo : z∈(C i.1).target :=
    P043QuotientAtlasAllRefinement.charts_target_subset (𝓡 4) C
      (outgoingCapFiniteDiffeomorph x d S hS anchor hn B)
      (P043OutgoingPhysical.base_zero x d n hn S anchor B hS)
      (P043OutgoingPhysical.base_add x d n hn S anchor B hS)
      (P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS) i hz
  calc
    _=nativeJetEnergy (Q).connection (Q).metric s m i z := by
      have H := energy_read Q r m s i z hz
      change energy Q r m s (pi ((Cs i).symm z))=_ at H
      rwa [hp] at H
    _=nativeJetEnergy (O).connection (O).metric
        (oldCore x d n hn S hS hAb anchor B D26 s) m i.1 z :=
      P043RotationOutgoingRefinementEnergy.energy_read x d n hn S hS hAb anchor B D26 s m i z hz
    _=_ := by
      have H := energy_read O r m (oldCore x d n hn S hS hAb anchor B D26 s) i.1 z hzo
      change energy O r m (oldCore x d n hn S hS hAb anchor B D26 s) ((C i.1).symm z)=_ at H
      rw [hpo] at H
      exact H.symm

#print axioms physical_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOrderedEnergy

end
end P043GlobalChannelEnergyAssemblyPart3

