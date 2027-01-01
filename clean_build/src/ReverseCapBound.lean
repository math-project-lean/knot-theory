import K036CapSquareReads
import CapsFromCylinder
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingDeckOrientation

open P043ChannelMeasureTransport P043GlobalOrderedChannelEnergy
open P043NativeEnergyIntegration
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 290000
private theorem half {k a b c d : ℝ} (ha : a ≤ k*b) (hc : c ≤ k*d) :
    a + (1/2:ℝ)*c ≤ k*(b+(1/2:ℝ)*d) := by linarith

namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "RawCharts" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) RawCharts cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)

variable (δ : ℝ)
local notation "QCap" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "QCyl" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "OCap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor B δ (-δ)
local notation "OCyl" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B δ (-δ)
local notation "invcap" => fromCylinder x d n hn S hS hAb anchor B D26 δ
local notation "capOld" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26


local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local notation "piN" => physicalProjection x d n
local notation "piZ" => P043PhysicalCylinderProjection.Incoming.projection n

theorem cap_sq (m : ℕ) (s : (QCap).TargetCore) : letI := CS;
    ‖(QCap).targetInsertion m s‖^2=
      (∫p,energy OCap 0 m (capOld s.1) p ∂(OCap).measure)+
      (1/2:ℝ)*(∫p,energy OCap 2 m (capOld (targetTwo QCap s.2)) p ∂(OCap).measure) := by
  letI := CS
  rw [P043GlobalIncomingEnergy.target_norm_sq x d n hn S hS hAb anchor B D26 δ (-δ) m]
  change (∫p,targetEnergy QCap m s (piN p) ∂(OCap).measure)=_
  calc
    _=(∫p,energy OCap 0 m (capOld s.1) p+
        (1/2:ℝ)*energy OCap 2 m (capOld (targetTwo QCap s.2)) p ∂(OCap).measure) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun (p : ActualIncomingNativeCap x d) => ?_)
      change targetEnergy QCap m s (piN p) =
        energy OCap 0 m (capOld s.1) p +
          (1/2:ℝ)*energy OCap 2 m (capOld (targetTwo QCap s.2)) p
      rw [P043GlobalOrderedChannelEnergy.target_read,P043GlobalIncomingOrderedEnergy.physical_read x d n hn S hS hAb anchor B D26 δ (-δ) m 0 s.1 p,P043GlobalIncomingOrderedEnergy.physical_read x d n hn S hS hAb anchor B D26 δ (-δ) m 2 (targetTwo QCap s.2) p]
    _=_ := by
      rw [integral_add (energy_integrable OCap 0 m (capOld s.1))
        ((energy_integrable OCap 2 m (capOld (targetTwo QCap s.2))).const_mul (1/2:ℝ)),integral_const_mul]

theorem cylinder_sq (m : ℕ) (s : (QCyl).TargetCore) : letI := CS;
    ‖(QCyl).targetInsertion m s‖^2=
      (∫p,energy OCyl 0 m (cylinderOld s.1) p ∂(OCyl).measure)+
      (1/2:ℝ)*(∫p,energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p ∂(OCyl).measure) := by
  letI := CS
  rw [P043GlobalCylinderEnergy.Incoming.target_norm_sq x d n hn S hS hAb anchor B D26 δ (-δ) m]
  change (∫p,targetEnergy QCyl m s (piZ p) ∂(OCyl).measure)=_
  calc
    _=(∫p,energy OCyl 0 m (cylinderOld s.1) p+
        (1/2:ℝ)*energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p ∂(OCyl).measure) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun (p : IncomingCylinder) => ?_)
      change targetEnergy QCyl m s (piZ p) =
        energy OCyl 0 m (cylinderOld s.1) p +
          (1/2:ℝ)*energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p
      rw [P043GlobalOrderedChannelEnergy.target_read,
        P043GlobalCylinderOrderedEnergy.Incoming.energy_read x d n hn S hS hAb anchor B D26 δ (-δ) m,
        P043GlobalCylinderOrderedEnergy.Incoming.energy_read x d n hn S hS hAb anchor B D26 δ (-δ) m]
    _=_ := by
      rw [integral_add (energy_integrable OCyl 0 m _)
        ((energy_integrable OCyl 2 m _).const_mul (1/2:ℝ)),integral_const_mul]

theorem cap_reverse_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (QCyl).TargetCore,
      ‖(QCap).targetInsertion m (invcap s)‖≤C0*‖(QCyl).targetInsertion m s‖ := by
  letI := CS
  obtain ⟨c0,hc0,H0⟩ := P043GlobalCapCylinderNativeBound.Incoming.inverse_integral_bound
    x d n hn S hS hAb anchor B δ (-δ) δ (-δ) 0 m
  obtain ⟨c2,hc2,H2⟩ := P043GlobalCapCylinderNativeBound.Incoming.inverse_integral_bound
    x d n hn S hS hAb anchor B δ (-δ) δ (-δ) 2 m
  refine ⟨c0+c2,add_nonneg hc0 hc2,?_⟩
  intro s
  have h0 := H0 (cylinderOld s.1)
  have h2 := H2 (cylinderOld (targetTwo QCyl s.2))
  have hn0 : 0≤∫p,energy OCyl 0 m (cylinderOld s.1) p ∂(OCyl).measure :=
    integral_nonneg (energy_nonneg OCyl 0 m (cylinderOld s.1))
  have hn2 : 0≤∫p,energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p ∂(OCyl).measure :=
    integral_nonneg (energy_nonneg OCyl 2 m (cylinderOld (targetTwo QCyl s.2)))
  have hc0' : c0^2≤(c0+c2)^2 := by nlinarith
  have hc2' : c2^2≤(c0+c2)^2 := by nlinarith
  have H0' := h0.trans (mul_le_mul_of_nonneg_right hc0' hn0)
  have H2' := h2.trans (mul_le_mul_of_nonneg_right hc2' hn2)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hc0 hc2) (norm_nonneg _))).mp
  have hr := fromCylinder_read x d n hn S hS hAb anchor B D26 δ s
  rw [mul_pow,cap_sq,cylinder_sq,hr.1,hr.2]
  k036_done half H0' H2'

#print axioms cap_sq
#print axioms cylinder_sq
#print axioms cap_reverse_bound
end Incoming
namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn


variable (δ : ℝ)
local notation "QCap" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "QCyl" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor B δ (-δ)
local notation "OCyl" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B δ (-δ)
local notation "invcap" => fromCylinder x d n hn S hS hAb anchor B D26 δ
local notation "capOld" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26


local instance : MeasurableSpace (N) := borel _
local instance : BorelSpace (N) := ⟨rfl⟩
local notation "piN" => KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical x d n hn
local notation "piZ" => P043PhysicalCylinderProjection.Outgoing.projection x d n

theorem cap_sq (m : ℕ) (s : (QCap).TargetCore) : letI := CS;
    ‖(QCap).targetInsertion m s‖^2=
      (∫p,energy OCap 0 m (capOld s.1) p ∂(OCap).measure)+
      (1/2:ℝ)*(∫p,energy OCap 2 m (capOld (targetTwo QCap s.2)) p ∂(OCap).measure) := by
  letI := CS
  rw [P043GlobalOutgoingEnergy.target_norm_sq x d n hn S hS hAb anchor B D26 δ (-δ) m]
  change (∫p,targetEnergy QCap m s (piN p) ∂(OCap).measure)=_
  calc
    _=(∫p,energy OCap 0 m (capOld s.1) p+
        (1/2:ℝ)*energy OCap 2 m (capOld (targetTwo QCap s.2)) p ∂(OCap).measure) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun (p : N) => ?_)
      change targetEnergy QCap m s (piN p) =
        energy OCap 0 m (capOld s.1) p +
          (1/2:ℝ)*energy OCap 2 m (capOld (targetTwo QCap s.2)) p
      rw [P043GlobalOrderedChannelEnergy.target_read,P043GlobalOutgoingOrderedEnergy.physical_read x d n hn S hS hAb anchor B D26 δ (-δ) 0 m s.1 p,P043GlobalOutgoingOrderedEnergy.physical_read x d n hn S hS hAb anchor B D26 δ (-δ) 2 m (targetTwo QCap s.2) p]
    _=_ := by
      rw [integral_add (energy_integrable OCap 0 m (capOld s.1))
        ((energy_integrable OCap 2 m (capOld (targetTwo QCap s.2))).const_mul (1/2:ℝ)),integral_const_mul]

theorem cylinder_sq (m : ℕ) (s : (QCyl).TargetCore) : letI := CS;
    ‖(QCyl).targetInsertion m s‖^2=
      (∫p,energy OCyl 0 m (cylinderOld s.1) p ∂(OCyl).measure)+
      (1/2:ℝ)*(∫p,energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p ∂(OCyl).measure) := by
  letI := CS
  rw [P043GlobalCylinderEnergy.Outgoing.target_norm_sq x d n hn S hS hAb anchor B D26 δ (-δ) m]
  change (∫p,targetEnergy QCyl m s (piZ p) ∂(OCyl).measure)=_
  calc
    _=(∫p,energy OCyl 0 m (cylinderOld s.1) p+
        (1/2:ℝ)*energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p ∂(OCyl).measure) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun (p : OutgoingCylinder x d n) => ?_)
      change targetEnergy QCyl m s (piZ p) =
        energy OCyl 0 m (cylinderOld s.1) p +
          (1/2:ℝ)*energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p
      rw [P043GlobalOrderedChannelEnergy.target_read,
        P043GlobalCylinderOrderedEnergy.Outgoing.energy_read x d n hn S hS hAb anchor B D26 δ (-δ) m,
        P043GlobalCylinderOrderedEnergy.Outgoing.energy_read x d n hn S hS hAb anchor B D26 δ (-δ) m]
    _=_ := by
      rw [integral_add (energy_integrable OCyl 0 m _)
        ((energy_integrable OCyl 2 m _).const_mul (1/2:ℝ)),integral_const_mul]

theorem cap_reverse_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (QCyl).TargetCore,
      ‖(QCap).targetInsertion m (invcap s)‖≤C0*‖(QCyl).targetInsertion m s‖ := by
  letI := CS
  obtain ⟨c0,hc0,H0⟩ := P043GlobalCapCylinderNativeBound.Outgoing.inverse_integral_bound
    x d n hn S hS hAb anchor B δ (-δ) δ (-δ) 0 m
  obtain ⟨c2,hc2,H2⟩ := P043GlobalCapCylinderNativeBound.Outgoing.inverse_integral_bound
    x d n hn S hS hAb anchor B δ (-δ) δ (-δ) 2 m
  refine ⟨c0+c2,add_nonneg hc0 hc2,?_⟩
  intro s
  have h0 := H0 (cylinderOld s.1)
  have h2 := H2 (cylinderOld (targetTwo QCyl s.2))
  have hn0 : 0≤∫p,energy OCyl 0 m (cylinderOld s.1) p ∂(OCyl).measure :=
    integral_nonneg (energy_nonneg OCyl 0 m (cylinderOld s.1))
  have hn2 : 0≤∫p,energy OCyl 2 m (cylinderOld (targetTwo QCyl s.2)) p ∂(OCyl).measure :=
    integral_nonneg (energy_nonneg OCyl 2 m (cylinderOld (targetTwo QCyl s.2)))
  have hc0' : c0^2≤(c0+c2)^2 := by nlinarith
  have hc2' : c2^2≤(c0+c2)^2 := by nlinarith
  have H0' := h0.trans (mul_le_mul_of_nonneg_right hc0' hn0)
  have H2' := h2.trans (mul_le_mul_of_nonneg_right hc2' hn2)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hc0 hc2) (norm_nonneg _))).mp
  have hr := fromCylinder_read x d n hn S hS hAb anchor B D26 δ s
  rw [mul_pow,cap_sq,cylinder_sq,hr.1,hr.2]
  k036_done half H0' H2'

#print axioms cap_sq
#print axioms cylinder_sq
#print axioms cap_reverse_bound
end Outgoing
end Knot036.Back
end
