import P043N01CapWeights
import P043RotationIncomingEnergy
import P043GlobalChannelEnergy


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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037IncomingAuxiliary P037IncomingGeometry
open P043RotationIncomingEnergy NativeFiniteJets P039FlatSignedSource
open P043ChannelMeasureTransport P043NativeEnergyIntegration P043GlobalChannelEnergy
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

def sourceNativeEnergy (s : (Q).SourceCore) : N→ℝ := fun p=>sourceEnergy Q m s (pi p)
def targetNativeEnergy (s : (Q).TargetCore) : N→ℝ := fun p=>targetEnergy Q m s (pi p)

theorem source_norm_sq (s : (Q).SourceCore) :
    ‖(Q).sourceInsertion m s‖^2=∫p,sourceNativeEnergy x d n hn S hS hAb anchor B D26 delta mu m s p ∂nu :=
  source_norm_sq_pullback Q m pi nu (physicalProjection_continuous x d n).measurable
    (P043IncomingPhysicalChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu) s

theorem target_norm_sq (s : (Q).TargetCore) :
    ‖(Q).targetInsertion m s‖^2=∫p,targetNativeEnergy x d n hn S hS hAb anchor B D26 delta mu m s p ∂nu :=
  target_norm_sq_pullback Q m pi nu (physicalProjection_continuous x d n).measurable
    (P043IncomingPhysicalChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu) s

theorem source_integrable (s : (Q).SourceCore) :
    Integrable (sourceNativeEnergy x d n hn S hS hAb anchor B D26 delta mu m s) nu :=
  source_pull_integrable Q m pi nu (physicalProjection_continuous x d n).measurable
    (P043IncomingPhysicalChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu) s

theorem target_integrable (s : (Q).TargetCore) :
    Integrable (targetNativeEnergy x d n hn S hS hAb anchor B D26 delta mu m s) nu :=
  target_pull_integrable Q m pi nu (physicalProjection_continuous x d n).measurable
    (P043IncomingPhysicalChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu) s

set_option backward.isDefEq.respectTransparency true in
private abbrev oldEnergyLiteral {q : ℕ}
    (s : QuotientCore x d n S hS hAb anchor D26 q)
    (i : P037IncomingGeometry.ChartIndex × Bool) (z : NativeE 4) : ℝ :=
  letI := CS
  @nativeJetEnergy N inferInstance A
    (nativeFibres x d S hS hAb anchor A)
    (fun _ => P043InitialFibreInstances.normed x d S hS hAb anchor)
    (fun _ => P043InitialFibreInstances.inner x d S hS hAb anchor)
    (nativeCoefficients x d S hS hAb anchor A) q
    (nativeOrdered x d S hS hAb anchor A q) Conn g
    (oldCore x d n hn S hS hAb anchor B D26 s) m i z

set_option backward.isDefEq.respectTransparency true in
theorem source_read (s : (Q).SourceCore) (i : P037IncomingGeometry.ChartIndex × Bool) (z : NativeE 4) :
    letI := CS
    z∈(C i).target→
    sourceNativeEnergy x d n hn S hS hAb anchor B D26 delta mu m s ((C i).symm z)=
      oldEnergyLiteral x d n hn S hS hAb anchor B D26 m s i z := by
  letI := CS
  intro hz
  unfold oldEnergyLiteral
  let L := radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hp : pi ((C i).symm z)=(Q).atlas.projection () (L ((C i).symm z)) := rfl
  change sourceEnergy Q m s (pi ((C i).symm z))=_
  have hpoint := congrArg (sourceEnergy Q m s) hp
  have hq := sourceEnergy_read Q m s () (L ((C i).symm z)) (mem_univ _)
  have hold := original_energy x d n hn S hS hAb anchor B D26 s m i z hz
  exact hpoint.trans (hq.trans hold)

theorem source_energy_read (s : (Q).SourceCore) (p : N) :
    letI := CS
    sourceEnergy Q m s (pi p)=
      sourceEnergy O m (oldCore x d n hn S hS hAb anchor B D26 s) p := by
  letI := CS
  obtain ⟨i,hi⟩ := cov p
  have hz : C i p∈(C i).target := (C i).map_source hi
  have h := source_read x d n hn S hS hAb anchor B D26 delta mu m s i (C i p) hz
  have hq := congrArg (sourceNativeEnergy x d n hn S hS hAb anchor B D26 delta mu m s)
    ((C i).left_inv hi)
  have ho := sourceEnergy_read O m (oldCore x d n hn S hS hAb anchor B D26 s) i (C i p) hz
  change sourceEnergy O m (oldCore x d n hn S hS hAb anchor B D26 s)
    ((C i).symm (C i p))=_ at ho
  have hoPoint := congrArg
    (sourceEnergy O m (oldCore x d n hn S hS hAb anchor B D26 s)) ((C i).left_inv hi)
  exact hq.symm.trans (h.trans (ho.symm.trans hoPoint))

theorem source_norm (s : (Q).SourceCore) :
    letI := CS
    ‖(Q).sourceInsertion m s‖=
      ‖(O).sourceInsertion m (oldCore x d n hn S hS hAb anchor B D26 s)‖ := by
  letI := CS
  exact source_norm_transport O m Q pi (physicalProjection_continuous x d n).measurable
    (P043IncomingPhysicalChannel.original_measure x d n hn S hS hAb anchor B D26 delta mu)
    (oldCore x d n hn S hS hAb anchor B D26 s) s
    (source_energy_read x d n hn S hS hAb anchor B D26 delta mu m s)

set_option backward.isDefEq.respectTransparency true in
theorem target_read (s : (Q).TargetCore) (i : P037IncomingGeometry.ChartIndex × Bool) (z : NativeE 4) :
    letI := CS
    z∈(C i).target→
    targetNativeEnergy x d n hn S hS hAb anchor B D26 delta mu m s ((C i).symm z)=
      oldEnergyLiteral x d n hn S hS hAb anchor B D26 m s.1 i z+
      (1/2:ℝ)*oldEnergyLiteral x d n hn S hS hAb anchor B D26 m (targetTwo Q s.2) i z := by
  letI := CS
  intro hz
  unfold oldEnergyLiteral
  let L := radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hp : pi ((C i).symm z)=(Q).atlas.projection () (L ((C i).symm z)) := rfl
  change targetEnergy Q m s (pi ((C i).symm z))=_
  have hpoint := congrArg (targetEnergy Q m s) hp
  have hq := P043GlobalChannelEnergy.target_read Q m s () (L ((C i).symm z)) (mem_univ _)
  have hscalar := original_energy x d n hn S hS hAb anchor B D26 s.1 m i z hz
  have htwo := original_energy x d n hn S hS hAb anchor B D26 (targetTwo Q s.2) m i z hz
  have hsum := congrArg₂ (fun a b : ℝ => a+(1/2:ℝ)*b) hscalar htwo
  exact hpoint.trans (hq.trans hsum)

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingEnergy.source_norm_sq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingEnergy.target_norm_sq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingEnergy.source_read
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingEnergy.target_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingEnergy
