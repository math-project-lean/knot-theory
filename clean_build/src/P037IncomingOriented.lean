import P037OrientedGeometry
import P037IncomingCalibration
import P037IncomingAuxiliaryMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingOriented
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original P037IncomingAuxiliary

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hβ : 0<β) (hβw : β≤capAttachmentWidth x d)

/-- Actual calibration by the original positive radial orientation. -/
def calibration :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    P037OrientedGeometry.CalibrationData (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact {
    sign := P037IncomingCalibration.sign x d β hβ hβw
    locally_constant := P037IncomingCalibration.sign_locallyConstant x d β hβ hβw
    square := P037IncomingCalibration.sign_square x d β hβ hβw
    calibrated := P037IncomingCalibration.sign_calibrated x d β hβ hβw }

def nativeAtlas : NativeAtlasData (ActualIncomingNativeCap x d) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact P037OrientedGeometry.atlas (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
    (calibration x d β hβ hβw) (P037IncomingShort.charts_cover x d β hβ hβw)

theorem nativeAtlas_dimension : (nativeAtlas x d β hβ hβw).dimension=4 := rfl

def laws : NativeAtlasLaws (nativeAtlas x d β hβ hβw) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact P037OrientedGeometry.laws (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
    (calibration x d β hβ hβw) (P037IncomingShort.charts_cover x d β hβ hβw)

universe u
variable (n : ℕ) (hn : 0<n) (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

/-- The prescribed original incoming metric on positive calibrated charts;
base coordinate and both tangent slots use the same fixed reflection. -/
def nativeMetric : NativeMetricData (nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact P037OrientedGeometry.metric (𝓡 4)
    (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS)

theorem nativeMetric_all_slots (i) (z v w : NativeE 4) :
    (nativeMetric x d n hn S anchor B hS).tensor i z v w =
      (P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor i.1
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm z)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm v)
        ((P037OrientedCharts.signEquiv (m := 4) i.2).symm w) := rfl

#print axioms calibration
#print axioms laws
#print axioms nativeMetric
#print axioms nativeMetric_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingOriented
