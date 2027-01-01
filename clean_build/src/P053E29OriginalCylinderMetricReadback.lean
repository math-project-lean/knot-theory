import P053E29OriginalPhysicalCylinderMetric
import P053E29OriginalCapHodge

/-! The actual two physical-cylinder quotients retain the full original
oriented chart metric, Levi-Civita coefficient field, and genuine Hodge
operator. These are literal constructor readbacks, with no geometric
commuting law introduced as a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalCylinderMetricReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (anchor : Circle) (G : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local notation "A" => P043IncomingCylinderAtlas.atlas n x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "A0" => P037ProductOriented.incomingCylinderAtlas
local notation "g" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor G
local notation "g0" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem metric_field (p : P043IncomingCylinderAtlas.ChartIndex) :
    (g).tensor p = (g0).tensor p.1 := rfl

/-- Equality of the complete coefficient functions also preserves every
ordinary coordinate derivative used by the actual LC construction. -/
theorem lc_field (p : P043IncomingCylinderAtlas.ChartIndex) :
    P026LC.nativeLC A g p = P026LC.nativeLC A0 g0 p.1 := rfl

variable (hAb : AbelianBoundary S)

theorem hodge_field (p : P043IncomingCylinderAtlas.ChartIndex) (z : NativeE 4)
    (T : NativeAlternating 4 2 (InitialFibre x d S hS hAb anchor)) :
    (P039ActualCapHodge.nativeData x d S hS hAb anchor A g b).star p z T =
      (P039ActualCapHodge.nativeData x d S hS hAb anchor A0 g0 b).star p.1 z T := rfl
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "A" => P043OutgoingCylinderAtlas.atlas x d n hn S hS anchor G
local notation "A0" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor G
local notation "g0" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor G
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem metric_field (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn) :
    (g).tensor p = (g0).tensor p.1 := rfl

theorem lc_field (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn) :
    P026LC.nativeLC A g p = P026LC.nativeLC A0 g0 p.1 := rfl

variable (hAb : AbelianBoundary S)

theorem hodge_field (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : NativeE 4)
    (T : NativeAlternating 4 2 (InitialFibre x d S hS hAb anchor)) :
    (P039ActualCapHodge.nativeData x d S hS hAb anchor A g b).star p z T =
      (P039ActualCapHodge.nativeData x d S hS hAb anchor A0 g0 b).star p.1 z T := rfl
end Outgoing

#print axioms Incoming.metric_field
#print axioms Incoming.lc_field
#print axioms Incoming.hodge_field
#print axioms Outgoing.metric_field
#print axioms Outgoing.lc_field
#print axioms Outgoing.hodge_field
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalCylinderMetricReadback
