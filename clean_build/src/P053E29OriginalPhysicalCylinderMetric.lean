import P053E29OriginalIncomingCylinderAtlas
import P053E29OriginalOutgoingCylinderAtlas
import P053E29OriginalLocalQuotientMetric
import P053E29OriginalRefinedGlobalMetric
import P037CylinderDeckMetric
/-! Literal old P037 product metrics in their unchanged positive cylinder
coordinate functions. The physical quotient uniformizers only restrict
the chart domains; every tensor value and every tangent slot is copied. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
open P043IncomingCylinderAtlas P043PhysicalCylinderProjection.Incoming
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "C" => incomingCylinderChartE4
local notation "A" => incomingCylinderData
local notation "D" => coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "gRaw" => P037CylinderMetric.incomingCylinder x d n hn S hS

theorem oldMetric_global_covariance : ∀k i j z,
    z∈(globalDeckChange SphereTimeModel oldCharts F k i j).source → ∀v w,
      (g).tensor j (globalDeckChange SphereTimeModel oldCharts F k i j z)
        (fderiv ℝ (globalDeckChange SphereTimeModel oldCharts F k i j) z v)
        (fderiv ℝ (globalDeckChange SphereTimeModel oldCharts F k i j) z w)=(g).tensor i z v w :=
  P043RefinedGlobalMetric.covariance SphereTimeModel C (A).sign (A).locally_constant
    incomingCylinderCharts_cover gRaw F (P037CylinderDeckMetric.incoming_global_chart x d n hn S hS)

def tensor (p : ChartIndex) (z : NativeE 4) : NativeE 4→L[ℝ]NativeE 4→L[ℝ]ℝ :=
  (g).tensor p.1 z

def metric : NativeMetricData (atlas n x d B.gamma B.gamma_pos B.gamma_lt_width.le) := by
  apply P043LocalQuotientMetric.metric SphereTimeModel (charts n) F D (tensor x d n hn S hS)
  · intro p
    exact ((g).smooth p.1).mono
      (P043QuotientAtlasAllRefinement.charts_target_subset SphereTimeModel oldCharts F
        (action_zero n) (action_add n) (orbit_type n) p)
  · intro p z hz v w
    exact (g).symmetric p.1 z hz.1 v w
  · intro p z hz v hv
    exact (g).positive p.1 z hz.1 v hv
  · intro k p q z hz v w
    exact oldMetric_global_covariance x d n hn S hS k p.1 q.1 z
      (P043QuotientAtlasAllRefinement.arrow_source SphereTimeModel oldCharts F
        (action_zero n) (action_add n) (orbit_type n) k p q z hz) v w

theorem tensor_oriented (p : ChartIndex) (z v w : NativeE 4) :
    (metric x d n hn S hS anchor B).tensor p z v w=(g).tensor p.1 z v w := rfl

theorem tensor_original (p : ChartIndex) (z v w : NativeE 4) :
    (metric x d n hn S hS anchor B).tensor p z v w=(gRaw).tensor p.1.1
      ((P037OrientedCharts.signEquiv (m:=4) p.1.2).symm z)
      ((P037OrientedCharts.signEquiv (m:=4) p.1.2).symm v)
      ((P037OrientedCharts.signEquiv (m:=4) p.1.2).symm w) := rfl
end Incoming

namespace Outgoing
open P043OutgoingCylinderAtlas P043PhysicalCylinderProjection.Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "C" => outgoingCylinderChartE4 x d n hn
local notation "A" => outgoingCylinderData x d n hn
local notation "oldC" => oldCharts x d n hn
local notation "newC" => charts x d n hn
local notation "D" => coverData x d n hn S hS anchor B
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "gRaw" => P037CylinderMetric.outgoingCylinder x d n hn S anchor B

theorem oldMetric_global_covariance : ∀k i j z,
    z∈(globalDeckChange OutgoingNativeProductModel oldC F k i j).source → ∀v w,
      (g).tensor j (globalDeckChange OutgoingNativeProductModel oldC F k i j z)
        (fderiv ℝ (globalDeckChange OutgoingNativeProductModel oldC F k i j) z v)
        (fderiv ℝ (globalDeckChange OutgoingNativeProductModel oldC F k i j) z w)=(g).tensor i z v w :=
  P043RefinedGlobalMetric.covariance OutgoingNativeProductModel C (A).sign (A).locally_constant
    (outgoingCylinderCharts_cover x d hn) gRaw F
    (P037CylinderDeckMetric.outgoing_global_chart x d n hn S anchor B)

def tensor (p : ChartIndex x d n hn) (z : NativeE 4) : NativeE 4→L[ℝ]NativeE 4→L[ℝ]ℝ :=
  (g).tensor p.1 z

def metric : NativeMetricData (atlas x d n hn S hS anchor B) := by
  apply P043LocalQuotientMetric.metric OutgoingNativeProductModel newC F D
    (tensor x d n hn S anchor B)
  · intro p
    exact ((g).smooth p.1).mono
      (P043QuotientAtlasAllRefinement.charts_target_subset OutgoingNativeProductModel oldC F
        (action_zero x d n hn) (action_add x d n hn) (orbit_type x d n hn) p)
  · intro p z hz v w
    exact (g).symmetric p.1 z hz.1 v w
  · intro p z hz v hv
    exact (g).positive p.1 z hz.1 v hv
  · intro k p q z hz v w
    exact oldMetric_global_covariance x d n hn S anchor B k p.1 q.1 z
      (P043QuotientAtlasAllRefinement.arrow_source OutgoingNativeProductModel oldC F
        (action_zero x d n hn) (action_add x d n hn) (orbit_type x d n hn) k p q z hz) v w

theorem tensor_oriented (p : ChartIndex x d n hn) (z v w : NativeE 4) :
    (metric x d n hn S hS anchor B).tensor p z v w=(g).tensor p.1 z v w := rfl

theorem tensor_original (p : ChartIndex x d n hn) (z v w : NativeE 4) :
    (metric x d n hn S hS anchor B).tensor p z v w=(gRaw).tensor p.1.1
      ((P037OrientedCharts.signEquiv (m:=4) p.1.2).symm z)
      ((P037OrientedCharts.signEquiv (m:=4) p.1.2).symm v)
      ((P037OrientedCharts.signEquiv (m:=4) p.1.2).symm w) := rfl
end Outgoing

#print axioms Incoming.metric
#print axioms Outgoing.metric
#print axioms Incoming.tensor_original
#print axioms Outgoing.tensor_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderMetric
