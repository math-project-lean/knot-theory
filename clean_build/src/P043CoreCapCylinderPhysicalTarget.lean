import P043CoreCapCylinderNativeTarget
import P043CoreCapCylinderPhysicalSource
import P043CoreCapCylinderGlobalTarget
import P043CoreCapCylinderGlobalSignedTwo
import P043CoreCapCylinderRefinementTarget
import P043CoreCapCylinderRefinementSignedTwo

set_option linter.unusedSectionVars false

/-! The genuine forward cap-to-cylinder TARGET terms on the literal N01
physical channel types. The incoming lift uses the actual radial Jacobian
on the full cap; the remaining quotient steps keep every original chart
value. The original signed law is proved before quotient descent. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPhysicalTarget
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P043RotationNativeCoordinates
private abbrev originalTargetCoreAddCommGroup
    (D : P036OriginalTargetDensity.OriginalNativeAnalyticChannel) :
    AddCommGroup D.TargetCore := by
  letI : AddCommGroup
      ↥(ActualNativeCores.TwoForm D.atlas D.colour D.adjoint D.alternating2) :=
    Submodule.addCommGroup
      (ActualNativeCores.TwoForm D.atlas D.colour D.adjoint D.alternating2)
  exact @Prod.instAddCommGroup _ _
    (Submodule.addCommGroup
      (ActualNativeCores.Scalar D.atlas D.colour D.adjoint (D.ordered 0)))
    (Submodule.addCommGroup
      (ActualNativeCores.selfDualSubmodule D.atlas D.colour D.adjoint D.alternating2 D.hodge))

private abbrev originalTargetCoreModule
    (D : P036OriginalTargetDensity.OriginalNativeAnalyticChannel) :
    Module ℝ D.TargetCore :=
  @Prod.instModule ℝ _ _ _ _ _
    (Submodule.module
      (ActualNativeCores.Scalar D.atlas D.colour D.adjoint (D.ordered 0)))
    (Submodule.module
      (ActualNativeCores.selfDualSubmodule D.atlas D.colour D.adjoint D.alternating2 D.hodge))

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cv0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g0" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cv0
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Dz" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "zg0" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "zg1" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "CP" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26
local notation "CN" => P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B
local notation "ZN" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26


def capLift (delta mu : ℝ) : (CP delta mu).TargetCore→ₗ[ℝ](CN delta).TargetCore := by
  letI := CS
  exact P043CoreCapCylinderGlobalTarget.target x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 g0 L
    (fun _ _=>rfl) Dc gq (fun _ _ _=>rfl)

theorem capLift_scalar_signed (delta mu : ℝ) (s : (CP delta mu).TargetCore) : letI := CS;
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
      (capLift x d n hn S hS hAb anchor B D26 delta mu s).1 := by
  letI := CS
  exact P043CoreCapCylinderGlobalTarget.ordered_signed x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 L
    base Dc (P043CoreCapCylinderPhysicalSource.Incoming.radial_conjugacy x d n hn S anchor B) 0 s.1

theorem capLift_two_signed (delta mu : ℝ) (s : (CP delta mu).TargetCore) : letI := CS;
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
      (NativeTargetJets.alternatingCoreToOrdered (CN delta).alternating2 ((CN delta).ordered 2)
        (capLift x d n hn S hS hAb anchor B D26 delta mu s).2.val) := by
  letI := CS
  change OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
    (NativeTargetJets.alternatingCoreToOrdered (CN delta).alternating2 ((CN delta).ordered 2)
      (P043CoreCapCylinderGlobalTarget.two x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 L Dc s.2.val))
  exact P043CoreCapCylinderGlobalSignedTwo.two_ordered_signed
    x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 L base Dc
    (P043CoreCapCylinderPhysicalSource.Incoming.radial_conjugacy x d n hn S anchor B) s.2.val

def nativeForward (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (CP capDelta capMu).TargetCore→ₗ[ℝ](ZN cylinderDelta cylinderMu).TargetCore :=
  (P043CoreCapCylinderNativeTarget.Incoming.toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu).comp
    (capLift x d n hn S hS hAb anchor B D26 capDelta capMu)

theorem forward_scalar_signed (capDelta capMu cylinderDelta cylinderMu : ℝ)
    (s : (CP capDelta capMu).TargetCore) :
    OrderedSigned x d S hS hAb anchor D26 SphereTimeModel Z zcv G
      (nativeForward x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu s).1 := by
  letI := CS
  change OrderedSigned x d S hS hAb anchor D26 SphereTimeModel Z zcv G
    (P043CoreCapCylinderNativeTarget.Incoming.toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu
      (capLift x d n hn S hS hAb anchor B D26 capDelta capMu s)).1
  rw [P043CoreCapCylinderNativeTarget.Incoming.scalar_read]
  exact P043CoreCapCylinderIncoming.toCylinder_signed x d n S hn hS hAb anchor B D26 0 _
    (capLift_scalar_signed x d n hn S hS hAb anchor B D26 capDelta capMu s)

theorem forward_two_signed (capDelta capMu cylinderDelta cylinderMu : ℝ)
    (s : (CP capDelta capMu).TargetCore) :
    OrderedSigned x d S hS hAb anchor D26 SphereTimeModel Z zcv G
      (NativeTargetJets.alternatingCoreToOrdered (ZN cylinderDelta cylinderMu).alternating2
        ((ZN cylinderDelta cylinderMu).ordered 2)
        (nativeForward x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu s).2.val) := by
  letI := CS
  change OrderedSigned x d S hS hAb anchor D26 SphereTimeModel Z zcv G
    (NativeTargetJets.alternatingCoreToOrdered (ZN cylinderDelta cylinderMu).alternating2
      ((ZN cylinderDelta cylinderMu).ordered 2)
      (P043CoreCapCylinderNativeTarget.Incoming.toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu
        (capLift x d n hn S hS hAb anchor B D26 capDelta capMu s)).2.val)
  rw [P043CoreCapCylinderNativeTarget.Incoming.ordered_two_read]
  exact P043CoreCapCylinderIncoming.toCylinder_signed x d n S hn hS hAb anchor B D26 2 _
    (capLift_two_signed x d n hn S hS hAb anchor B D26 capDelta capMu s)


def toCylinder (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (CP capDelta capMu).TargetCore→ₗ[ℝ](ZP cylinderDelta cylinderMu).TargetCore := by
  letI : AddCommGroup (CP capDelta capMu).TargetCore :=
    originalTargetCoreAddCommGroup (CP capDelta capMu)
  letI : Module ℝ (CP capDelta capMu).TargetCore :=
    originalTargetCoreModule (CP capDelta capMu)
  exact P043CoreCapCylinderRefinementTarget.descendLinear x d S hS hAb anchor D26
    SphereTimeModel Z zcv G h0 ha ht Dz zg0 zg1 (fun _ _=>rfl)
    (nativeForward x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu)
    (forward_scalar_signed x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu)
    (forward_two_signed x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu)
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "h0c" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "hac" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "htc" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "Dc" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "g0" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gq" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ht" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Dz" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "zg0" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "zg1" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor B
local notation "CP" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26
local notation "CN" => P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B
local notation "ZN" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26


def capLift (delta mu : ℝ) : (CP delta mu).TargetCore→ₗ[ℝ](CN delta).TargetCore := by
  letI := CS
  exact P043CoreCapCylinderRefinementTarget.upTarget x d S hS hAb anchor D26
    (𝓡 4) C cv base h0c hac htc Dc g0 gq (fun _ _=>rfl)

theorem capLift_scalar_signed (delta mu : ℝ) (s : (CP delta mu).TargetCore) : letI := CS;
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
      (capLift x d n hn S hS hAb anchor B D26 delta mu s).1 := by
  letI := CS
  exact P043CoreCapCylinderRefinementTarget.upOrdered_signed x d S hS hAb anchor D26
    (𝓡 4) C cv base h0c hac htc Dc 0 s.1

theorem capLift_two_signed (delta mu : ℝ) (s : (CP delta mu).TargetCore) : letI := CS;
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
      (NativeTargetJets.alternatingCoreToOrdered (CN delta).alternating2 ((CN delta).ordered 2)
        (capLift x d n hn S hS hAb anchor B D26 delta mu s).2.val) := by
  letI := CS
  change OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base
    (NativeTargetJets.alternatingCoreToOrdered (CN delta).alternating2 ((CN delta).ordered 2)
      (P043CoreCapCylinderRefinementTarget.upTwo x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc s.2.val))
  exact P043CoreCapCylinderRefinementSignedTwo.upTwo_ordered_signed
    x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc s.2.val

def nativeForward (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (CP capDelta capMu).TargetCore→ₗ[ℝ](ZN cylinderDelta cylinderMu).TargetCore :=
  (P043CoreCapCylinderNativeTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu).comp
    (capLift x d n hn S hS hAb anchor B D26 capDelta capMu)

theorem forward_scalar_signed (capDelta capMu cylinderDelta cylinderMu : ℝ)
    (s : (CP capDelta capMu).TargetCore) :
    OrderedSigned x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G
      (nativeForward x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu s).1 := by
  letI := CS
  change OrderedSigned x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G
    (P043CoreCapCylinderNativeTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu
      (capLift x d n hn S hS hAb anchor B D26 capDelta capMu s)).1
  rw [P043CoreCapCylinderNativeTarget.Outgoing.scalar_read]
  exact P043CoreCapCylinderOutgoing.toCylinder_signed x d n S hn hS hAb anchor B D26 0 _
    (capLift_scalar_signed x d n hn S hS hAb anchor B D26 capDelta capMu s)

theorem forward_two_signed (capDelta capMu cylinderDelta cylinderMu : ℝ)
    (s : (CP capDelta capMu).TargetCore) :
    OrderedSigned x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G
      (NativeTargetJets.alternatingCoreToOrdered (ZN cylinderDelta cylinderMu).alternating2
        ((ZN cylinderDelta cylinderMu).ordered 2)
        (nativeForward x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu s).2.val) := by
  letI := CS
  change OrderedSigned x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G
    (NativeTargetJets.alternatingCoreToOrdered (ZN cylinderDelta cylinderMu).alternating2
      ((ZN cylinderDelta cylinderMu).ordered 2)
      (P043CoreCapCylinderNativeTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu
        (capLift x d n hn S hS hAb anchor B D26 capDelta capMu s)).2.val)
  rw [P043CoreCapCylinderNativeTarget.Outgoing.ordered_two_read]
  exact P043CoreCapCylinderOutgoing.toCylinder_signed x d n S hn hS hAb anchor B D26 2 _
    (capLift_two_signed x d n hn S hS hAb anchor B D26 capDelta capMu s)


def toCylinder (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (CP capDelta capMu).TargetCore→ₗ[ℝ](ZP cylinderDelta cylinderMu).TargetCore := by
  letI : AddCommGroup (CP capDelta capMu).TargetCore :=
    originalTargetCoreAddCommGroup (CP capDelta capMu)
  letI : Module ℝ (CP capDelta capMu).TargetCore :=
    originalTargetCoreModule (CP capDelta capMu)
  exact P043CoreCapCylinderRefinementTarget.descendLinear x d S hS hAb anchor D26
    OutgoingNativeProductModel Z zcv G h0 ha ht Dz zg0 zg1 (fun _ _=>rfl)
    (nativeForward x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu)
    (forward_scalar_signed x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu)
    (forward_two_signed x d n hn S hS hAb anchor B D26 capDelta capMu cylinderDelta cylinderMu)
end Outgoing

#print axioms Incoming.toCylinder
#print axioms Outgoing.toCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPhysicalTarget
