import P043GlobalCapCylinderNativeBound
import P043GlobalCapCylinderPhysicalReadback
import P043GlobalIncomingEnergy
import P043GlobalOutgoingEnergy
import P043GlobalCylinderEnergy
/-! Actual cap/cylinder SOURCE maps on the literal N01 physical channels.
The full positive-cover maps are passed through the already proved signed
finite-quotient equivalences; no channel or receiver type is substituted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderSourceBound
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingDeckOrientation

open P043ChannelMeasureTransport
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "RawCharts" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) RawCharts cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) RawCharts cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "Zs" => P043IncomingCylinderAtlas.charts n
local notation "Dz" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le

variable (dc mc dz mz : ℝ)
local notation "QCap" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 dc mc
local notation "QCyl" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz
local notation "OCap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor B dc mc
local notation "OCyl" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B dz mz
local notation "forward" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "backward" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "capOld" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26

theorem forward_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (QCap).SourceCore,
      ‖(QCyl).sourceInsertion m (forward s)‖≤C0*‖(QCap).sourceInsertion m s‖ := by
  letI := CS
  obtain ⟨C0,hC0,H⟩ := P043GlobalCapCylinderNativeBound.Incoming.forward_integral_bound
    x d n hn S hS hAb anchor B dc mc dz mz 1 m
  refine ⟨C0,hC0,?_⟩
  intro s
  rw [P043GlobalCylinderEnergy.Incoming.source_norm x d n hn S hS hAb anchor B D26 dz mz m,
    P043GlobalIncomingEnergy.source_norm x d n hn S hS hAb anchor B D26 dc mc m,
    P043GlobalCapCylinderPhysicalReadback.Incoming.forward_old]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp
  rw [mul_pow,source_norm_sq_integral,source_norm_sq_integral]
  exact H (capOld s)

theorem inverse_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (QCyl).SourceCore,
      ‖(QCap).sourceInsertion m (backward s)‖≤C0*‖(QCyl).sourceInsertion m s‖ := by
  letI := CS
  obtain ⟨C0,hC0,H⟩ := P043GlobalCapCylinderNativeBound.Incoming.inverse_integral_bound
    x d n hn S hS hAb anchor B dc mc dz mz 1 m
  refine ⟨C0,hC0,?_⟩
  intro s
  rw [P043GlobalIncomingEnergy.source_norm x d n hn S hS hAb anchor B D26 dc mc m,
    P043GlobalCylinderEnergy.Incoming.source_norm x d n hn S hS hAb anchor B D26 dz mz m,
    P043GlobalCapCylinderPhysicalReadback.Incoming.inverse_old]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp
  rw [mul_pow,source_norm_sq_integral,source_norm_sq_integral]
  exact H (cylinderOld s)
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "Dc" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "Zs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "Dz" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B


variable (dc mc dz mz : ℝ)
local notation "QCap" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 dc mc
local notation "QCyl" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor B dc mc
local notation "OCyl" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B dz mz
local notation "forward" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "backward" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "capOld" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26

theorem forward_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (QCap).SourceCore,
      ‖(QCyl).sourceInsertion m (forward s)‖≤C0*‖(QCap).sourceInsertion m s‖ := by
  letI := CS
  obtain ⟨C0,hC0,H⟩ := P043GlobalCapCylinderNativeBound.Outgoing.forward_integral_bound
    x d n hn S hS hAb anchor B dc mc dz mz 1 m
  refine ⟨C0,hC0,?_⟩
  intro s
  rw [P043GlobalCylinderEnergy.Outgoing.source_norm x d n hn S hS hAb anchor B D26 dz mz m,
    P043GlobalOutgoingEnergy.source_norm x d n hn S hS hAb anchor B D26 dc mc m,
    P043GlobalCapCylinderPhysicalReadback.Outgoing.forward_old]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp
  rw [mul_pow,source_norm_sq_integral,source_norm_sq_integral]
  exact H (capOld s)

theorem inverse_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (QCyl).SourceCore,
      ‖(QCap).sourceInsertion m (backward s)‖≤C0*‖(QCyl).sourceInsertion m s‖ := by
  letI := CS
  obtain ⟨C0,hC0,H⟩ := P043GlobalCapCylinderNativeBound.Outgoing.inverse_integral_bound
    x d n hn S hS hAb anchor B dc mc dz mz 1 m
  refine ⟨C0,hC0,?_⟩
  intro s
  rw [P043GlobalOutgoingEnergy.source_norm x d n hn S hS hAb anchor B D26 dc mc m,
    P043GlobalCylinderEnergy.Outgoing.source_norm x d n hn S hS hAb anchor B D26 dz mz m,
    P043GlobalCapCylinderPhysicalReadback.Outgoing.inverse_old]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp
  rw [mul_pow,source_norm_sq_integral,source_norm_sq_integral]
  exact H (cylinderOld s)
end Outgoing

#print axioms Incoming.forward_bound
#print axioms Incoming.inverse_bound
#print axioms Outgoing.forward_bound
#print axioms Outgoing.inverse_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderSourceBound
