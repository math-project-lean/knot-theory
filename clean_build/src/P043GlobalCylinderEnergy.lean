import P043RotationCylinderRefinementEnergy
import P043IncomingCylinderChannel
import P043OutgoingCylinderChannel
import P043GlobalChannelEnergy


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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCylinderEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG26CanonicalFibre Geometry.GG41Product
open P037OriginalFlat P037ActualNative NativeFiniteJets P039FlatSignedSource
open P043ChannelMeasureTransport P043NativeEnergyIntegration P043GlobalChannelEnergy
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


theorem source_energy_read (s : (Q).SourceCore) (p : N) :
    sourceEnergy Q m s (pi p)=
      sourceEnergy O m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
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
    ‖(Q).sourceInsertion m s‖=
      ‖(O).sourceInsertion m (oldCore x d n hn S hS hAb anchor B D26 s)‖ := by
  exact source_norm_transport O m Q pi
    (P043PhysicalCylinderProjection.Incoming.projection_continuous n).measurable
    (P043IncomingCylinderChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu)
    (oldCore x d n hn S hS hAb anchor B D26 s) s
    (source_energy_read x d n hn S hS hAb anchor B D26 delta mu m s)


theorem target_energy_read (s : (Q).TargetCore) (i : P043IncomingCylinderAtlas.ChartIndex) (z : NativeE 4)
    (hz : z∈(Cs i).target) :
    targetEnergy Q m s (pi ((Cs i).symm z))=
      nativeJetEnergy Conn g (oldCore x d n hn S hS hAb anchor B D26 s.1) m i.1 z+
      (1/2:ℝ)*nativeJetEnergy Conn g
        (oldCore x d n hn S hS hAb anchor B D26 (targetTwo Q s.2)) m i.1 z := by
  have hread := P043GlobalChannelEnergy.target_read Q m s i z hz
  have hzero := energy_read x d n hn S hS hAb anchor B D26 s.1 m i z hz
  have htwo := energy_read x d n hn S hS hAb anchor B D26 (targetTwo Q s.2) m i z hz
  exact hread.trans (congrArg₂ (fun a b : ℝ => a + (1/2:ℝ)*b) hzero htwo)


theorem target_norm_sq (s : (Q).TargetCore) :
    ‖(Q).targetInsertion m s‖^2=∫p,targetEnergy Q m s (pi p) ∂nu :=
  target_norm_sq_pullback Q m pi nu
    (P043PhysicalCylinderProjection.Incoming.projection_continuous n).measurable
    (P043IncomingCylinderChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu) s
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


theorem source_energy_read (s : (Q).SourceCore) (p : N) :
    sourceEnergy Q m s (pi p)=
      sourceEnergy O m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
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
    ‖(Q).sourceInsertion m s‖=
      ‖(O).sourceInsertion m (oldCore x d n hn S hS hAb anchor B D26 s)‖ := by
  exact source_norm_transport O m Q pi
    (P043PhysicalCylinderProjection.Outgoing.projection_continuous x d n).measurable
    (P043OutgoingCylinderChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu)
    (oldCore x d n hn S hS hAb anchor B D26 s) s
    (source_energy_read x d n hn S hS hAb anchor B D26 delta mu m s)


theorem target_energy_read (s : (Q).TargetCore) (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : NativeE 4)
    (hz : z∈(Cs i).target) :
    targetEnergy Q m s (pi ((Cs i).symm z))=
      nativeJetEnergy Conn g (oldCore x d n hn S hS hAb anchor B D26 s.1) m i.1 z+
      (1/2:ℝ)*nativeJetEnergy Conn g
        (oldCore x d n hn S hS hAb anchor B D26 (targetTwo Q s.2)) m i.1 z := by
  have hread := P043GlobalChannelEnergy.target_read Q m s i z hz
  have hzero := energy_read x d n hn S hS hAb anchor B D26 s.1 m i z hz
  have htwo := energy_read x d n hn S hS hAb anchor B D26 (targetTwo Q s.2) m i z hz
  exact hread.trans (congrArg₂ (fun a b : ℝ => a + (1/2:ℝ)*b) hzero htwo)


theorem target_norm_sq (s : (Q).TargetCore) :
    ‖(Q).targetInsertion m s‖^2=∫p,targetEnergy Q m s (pi p) ∂nu :=
  target_norm_sq_pullback Q m pi nu
    (P043PhysicalCylinderProjection.Outgoing.projection_continuous x d n).measurable
    (P043OutgoingCylinderChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu) s
end Outgoing

#print axioms Incoming.source_norm
#print axioms Outgoing.source_norm
#print axioms Incoming.target_energy_read
#print axioms Outgoing.target_energy_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCylinderEnergy

