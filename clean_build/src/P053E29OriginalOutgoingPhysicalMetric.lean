import P053E29OriginalOutgoingPhysicalAtlas
import P053E29OriginalLocalQuotientMetric
import P053E29OriginalRefinedGlobalMetric
import P037AuxiliaryDeckMetric
/-! The actual outgoing metric is the preserved original cap/product metric
in precisely the same oriented coordinate functions. Restricting the
uniformizer sources changes no metric value or tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical Geometry.GG41Original
open P037NativeAtlas P037OriginalFlat P037ActualNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "C" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "A" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "oldC" => oldCharts x d n hn S anchor B hS
local notation "oldCov" => oldCharts_cover x d n hn S anchor B hS
local notation "newC" => charts x d n hn S anchor B hS
local notation "D" => coverData x d n hn S anchor B hS
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gRaw" => P037OutgoingMetric.nativeMetric x d n hn S anchor B hS
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn

def ChartIndex :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  P043QuotientAtlasAllRefinement.Index (𝓡 4) oldC

def oldChartIndex (p : ChartIndex x d n hn S anchor B hS) := p.1

theorem oldMetric_global_covariance :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    ∀k i j z,z∈(globalDeckChange (𝓡 4) oldC F k i j).source → ∀v w,
      (g).tensor j (globalDeckChange (𝓡 4) oldC F k i j z)
        (fderiv ℝ (globalDeckChange (𝓡 4) oldC F k i j) z v)
        (fderiv ℝ (globalDeckChange (𝓡 4) oldC F k i j) z w)=(g).tensor i z v w := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact P043RefinedGlobalMetric.covariance (𝓡 4) C (A).sign (A).locally_constant
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B) gRaw F
    (P037AuxiliaryDeckMetric.outgoing_global_chart x d n hn S anchor B hS)

/-- Exact old oriented metric, on the unchanged coordinate function. -/
def tensor (p : ChartIndex x d n hn S anchor B hS) (z : NativeE 4) : NativeE 4 →L[ℝ] NativeE 4 →L[ℝ] ℝ :=
  (g).tensor (oldChartIndex x d n hn S anchor B hS p) z

def metric : NativeMetricData (atlas x d n hn S anchor B hS) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply P043LocalQuotientMetric.metric (𝓡 4) newC F D (tensor x d n hn S anchor B hS)
  · intro p
    exact ((g).smooth (oldChartIndex x d n hn S anchor B hS p)).mono
      (P043QuotientAtlasAllRefinement.charts_target_subset (𝓡 4) oldC F
        (base_zero x d n hn S anchor B hS) (base_add x d n hn S anchor B hS)
        (base_orbit_type x d n hn S anchor B hS) p)
  · intro p z hz v w
    exact (g).symmetric (oldChartIndex x d n hn S anchor B hS p) z hz.1 v w
  · intro p z hz v hv
    exact (g).positive (oldChartIndex x d n hn S anchor B hS p) z hz.1 v hv
  · intro k p q z hz v w
    exact oldMetric_global_covariance x d n hn S anchor B hS k
      (oldChartIndex x d n hn S anchor B hS p) (oldChartIndex x d n hn S anchor B hS q)
      z (P043QuotientAtlasAllRefinement.arrow_source (𝓡 4) oldC F
        (base_zero x d n hn S anchor B hS) (base_add x d n hn S anchor B hS)
        (base_orbit_type x d n hn S anchor B hS) k p q z hz) v w

theorem metric_oriented_all_slots (p : ChartIndex x d n hn S anchor B hS) (z v w : NativeE 4) :
    (metric x d n hn S anchor B hS).tensor p z v w=
      (g).tensor (oldChartIndex x d n hn S anchor B hS p) z v w := rfl

theorem metric_original_all_slots (p : ChartIndex x d n hn S anchor B hS) (z v w : NativeE 4) :
    (metric x d n hn S anchor B hS).tensor p z v w=
      (gRaw).tensor (oldChartIndex x d n hn S anchor B hS p).1
        ((P037OrientedCharts.signEquiv (m:=4) (oldChartIndex x d n hn S anchor B hS p).2).symm z)
        ((P037OrientedCharts.signEquiv (m:=4) (oldChartIndex x d n hn S anchor B hS p).2).symm v)
        ((P037OrientedCharts.signEquiv (m:=4) (oldChartIndex x d n hn S anchor B hS p).2).symm w) := rfl

#print axioms oldMetric_global_covariance
#print axioms metric
#print axioms metric_original_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
