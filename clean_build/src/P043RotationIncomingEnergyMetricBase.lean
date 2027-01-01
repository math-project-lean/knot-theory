import P043RotationAugmentedMetric
import P043EuclideanMetricPullback
import P053E29OriginalIncomingPhysicalMetric
import P043OrientedMetricRechart
import P037IncomingOriented

/-! Exact positive incoming auxiliary metric compared with the literal
physical quotient metric. Both sides retain the same radial map, including
its tip. The prescribed sign refinement preserves its intrinsic metric. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original
open P037IncomingAuxiliary P037IncomingGeometry P043RotationAugmentedMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "cs" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cov0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g0" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cov" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cov0
local notation "g" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "Aa" => P043RotationAugmentedMetric.atlas (𝓡 4) C L
local notation "ga" => P043RotationAugmentedMetric.metric (𝓡 4) C cov g L


theorem new_metric :
    letI := cs; (ga).tensor (.inr ())=(gq).tensor () := by
  letI := cs
  funext z
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  exact P043OrientedMetricRechart.chartTensor_read (𝓡 4) C0 cal cov0 g0
    (L).toPartialDiffeomorph z v t


#print axioms new_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingEnergy
