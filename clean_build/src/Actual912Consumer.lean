import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartCalibrationFamily
import Outgoing911CurrentGate
noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open GC01
/-- The original calibration is a nonvanishing locally fixed sign in the same
current 894 physical environment, including original axis-centred charts. -/
theorem actual912_calibration_nonzero_and_germ
    (x:TargetSpectralPoint) (d:SourceEndpointContracts.SourceWorkingDisk x)
    (n:ℕ) (hn:0<n) (i:CapFilledCarrier x d n) (z:EuclideanHalfSpace 4)
    (hz:z∈(capFilledChartAt x d n hn i).target) :
    actualFilledCoordinateCalibration x d n i z≠0 ∧
    ∀ᶠ y in 𝓝 z, actualFilledCoordinateCalibration x d n i y=
      actualFilledCoordinateCalibration x d n i z :=by
  refine ⟨?_,actualFilledCoordinateCalibration_locallyConstant x d n hn i z hz⟩
  intro eq
  have h:=actualFilledCoordinateCalibration_sq x d n i z
  rw [eq,zero_pow (by decide)] at h
  exact zero_ne_one h
#print axioms actual912_calibration_nonzero_and_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
