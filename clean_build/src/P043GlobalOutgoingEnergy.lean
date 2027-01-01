import P043N01CapWeights
import P043RotationOutgoingRefinementEnergy
import P043GlobalChannelEnergy


/-! The whole outgoing physical source norm is exactly the original
positive native norm of the actual restricted core. The target energy is
read in the same true charts with its genuine half-exterior normalization. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative NativeFiniteJets P039FlatSignedSource
open P043RotationOutgoingRefinementEnergy P043ChannelMeasureTransport
open P043NativeEnergyIntegration P043GlobalChannelEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (delta mu : ℝ) (m : ℕ)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space X := outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "A" => P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "Q" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 delta mu
local notation "O" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor B delta mu
local notation "nu" => P039ActualCapMeasure.Outgoing.physicalNativeMeasure x d n hn S anchor B
local notation "pi" => outgoingNativeToPhysical x d n hn


theorem source_energy_read (s : (Q).SourceCore) (p : N) :
    letI := CS
    sourceEnergy Q m s (pi p)=
      sourceEnergy O m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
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
    _ = nativeJetEnergy (Q).connection (Q).metric s m i z := by
      have h := sourceEnergy_read Q m s i z hz
      change sourceEnergy Q m s (pi ((Cs i).symm z))=_ at h
      rwa [hp] at h
    _ = nativeJetEnergy Conn g (oldCore x d n hn S hS hAb anchor B D26 s) m i.1 z :=
      energy_read x d n hn S hS hAb anchor B D26 s m i z hz
    _ = _ := by
      have h := sourceEnergy_read O m (oldCore x d n hn S hS hAb anchor B D26 s) i.1 z hzo
      change sourceEnergy O m (oldCore x d n hn S hS hAb anchor B D26 s)
        ((C i.1).symm z)=_ at h
      rw [hpo] at h
      exact h.symm


theorem source_norm (s : (Q).SourceCore) :
    letI := CS
    ‖(Q).sourceInsertion m s‖=
      ‖(O).sourceInsertion m (oldCore x d n hn S hS hAb anchor B D26 s)‖ := by
  letI := CS
  exact source_norm_transport O m Q pi
    (outgoingNativeToPhysical_continuous x d n hn).measurable
    (P043OutgoingPhysical.original_measure x d n hn S hS hAb anchor B D26 delta mu)
    (oldCore x d n hn S hS hAb anchor B D26 s) s
    (source_energy_read x d n hn S hS hAb anchor B D26 delta mu m s)


theorem target_energy_read (s : (Q).TargetCore)
    (i : P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS) (z : NativeE 4) :
    letI := CS
    z∈(Cs i).target→
    targetEnergy Q m s (pi ((Cs i).symm z))=
      nativeJetEnergy Conn g (oldCore x d n hn S hS hAb anchor B D26 s.1) m i.1 z+
      (1/2:ℝ)*nativeJetEnergy Conn g
        (oldCore x d n hn S hS hAb anchor B D26 (targetTwo Q s.2)) m i.1 z := by
  letI := CS
  intro hz
  have hread := P043GlobalChannelEnergy.target_read Q m s i z hz
  have hzero := energy_read x d n hn S hS hAb anchor B D26 s.1 m i z hz
  have htwo := energy_read x d n hn S hS hAb anchor B D26 (targetTwo Q s.2) m i z hz
  exact hread.trans (congrArg₂ (fun a b : ℝ => a + (1/2:ℝ)*b) hzero htwo)


theorem target_norm_sq (s : (Q).TargetCore) :
    ‖(Q).targetInsertion m s‖^2=∫p,targetEnergy Q m s (pi p) ∂nu :=
  target_norm_sq_pullback Q m pi nu
    (outgoingNativeToPhysical_continuous x d n hn).measurable
    (P043OutgoingPhysical.original_measure x d n hn S hS hAb anchor B D26 delta mu) s

#print axioms source_energy_read
#print axioms source_norm
#print axioms target_energy_read
#print axioms target_norm_sq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingEnergy
