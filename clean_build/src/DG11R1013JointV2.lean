import DG11R1009CanonicalDegrees
import DG11R1005NormalReversal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ProductChartPositiveOverlap
noncomputable section
open KnotHolonomy.ContractRevision20261117.SourceForward0306
#check PD06.surfacePointCorrection_pos
#check PD05.actualPointOrientationCorrection_det_pos
#check ContinuousLinearEquiv.prodCongr
#check LinearMap.det_prodMap
#check GC11.positive_product_jacobian
#print GC11.positive_product_jacobian
#print axioms PD06.surfacePointCorrection_pos
#print axioms PD05.actualPointOrientationCorrection_det_pos

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
theorem original_signed_native_correction (s:ℝ) (h:s^2=1) :
 0<(PD05.actualPointOrientationCorrection s).det*s :=
 PD05.actualPointOrientationCorrection_det_pos s h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
