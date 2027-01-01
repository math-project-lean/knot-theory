import Actual912Consumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalInteriorPointOrientation
noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open GC01
/-- The same actual interior chart transition has nonzero determinant and the
original calibrated sign, with the exact filled point and original chart values. -/
theorem actual916_transition_nonzero_and_calibrated
    (x:TargetSpectralPoint) (d:SourceEndpointContracts.SourceWorkingDisk x)
    (n:ℕ) (hn:0<n) (i j y:CapFilledCarrier x d n)
    (hi:y∈(capFilledChartAt x d n hn i).source)
    (hj:y∈(capFilledChartAt x d n hn j).source)
    (hp:0<(capFilledChartAt x d n hn i y).val.ofLp 0) :
    let D:=fderiv ℝ (actualOriginalEuclideanTransition x d n hn i j)
      ((modelWithCornersEuclideanHalfSpace 4) (capFilledChartAt x d n hn i y))
    0<actualFilledPointCalibration x d n hn j y * D.det *
      actualFilledPointCalibration x d n hn i y ∧ D.det≠0 :=by
  intro D
  have h:=actualOriginalInteriorTransition_point_positive x d n hn i j y hi hj hp
  change 0<actualFilledPointCalibration x d n hn j y * D.det *
    actualFilledPointCalibration x d n hn i y at h
  refine ⟨h,?_⟩
  intro hz
  rw [hz,mul_zero,zero_mul] at h
  exact (lt_irrefl 0) h
#print axioms actual916_transition_nonzero_and_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
