import P037GlobalCoordinateCalibration
import P037IncomingRadialDiffeomorph

/-! The actual incoming cap is oriented by its unchanged global radial
coordinates.  The signs below are computed from those genuine coordinate
Jacobians on each actual chart source.  No positivity or orientation output
is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingCalibration
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037IncomingAuxiliary P037IncomingGeometry P037SmoothGluing P037NativeAtlas

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)

def charts :=
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  coverPartialDiffeomorph
  (P037IncomingShort.charts x d β hβ hβw)
  (P037IncomingShort.charts_cover x d β hβ hβw)
  (P037IncomingShort.charts_smooth x d β hβ hβw)

def sign (i) (p : (charts x d β hβ hβw i).source) : ℝ := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact P037GlobalCalibration.sourceSign (𝓡 4) (charts x d β hβ hβw)
    (radialDiffeomorph x d β hβ hβw) i p

theorem sign_locallyConstant (i) : IsLocallyConstant (sign x d β hβ hβw i) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact P037GlobalCalibration.sourceSign_locallyConstant (𝓡 4) (charts x d β hβ hβw)
    (radialDiffeomorph x d β hβ hβw) i

theorem sign_square (i) (p : (charts x d β hβ hβw i).source) :
    (sign x d β hβ hβw i p)^2=1 := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact P037GlobalCalibration.sourceSign_square (𝓡 4) (charts x d β hβ hβw)
    (radialDiffeomorph x d β hβ hβw) i p

theorem sign_calibrated (i j) (p : ActualIncomingNativeCap x d)
    (hi : p ∈ (charts x d β hβ hβw i).source)
    (hj : p ∈ (charts x d β hβ hβw j).source) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    0 < sign x d β hβ hβw i ⟨p,hi⟩ * sign x d β hβ hβw j ⟨p,hj⟩ *
      (fderiv ℝ (overlap (𝓡 4) (charts x d β hβ hβw) i j)
        (charts x d β hβ hβw i p)).det := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact P037GlobalCalibration.sourceSign_calibrated (𝓡 4) (charts x d β hβ hβw)
    (radialDiffeomorph x d β hβ hβw) i j p hi hj

/-- Exact readback of the calibration into the prescribed original global
radial orientation, with the genuine inverse chart derivative. -/
theorem sign_radialJacobian_positive (i) (p : (charts x d β hβ hβw i).source) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    0 < sign x d β hβ hβw i p *
      P037GlobalCalibration.jacobian (𝓡 4) (charts x d β hβ hβw)
        (radialDiffeomorph x d β hβ hβw) i (charts x d β hβ hβw i p.val) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  exact P037GlobalCalibration.coordinateSign_jacobian_pos (𝓡 4) (charts x d β hβ hβw)
    (radialDiffeomorph x d β hβ hβw) i _ ((charts x d β hβ hβw i).map_source p.property)

#print axioms sign_locallyConstant
#print axioms sign_calibrated
#print axioms sign_radialJacobian_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingCalibration
