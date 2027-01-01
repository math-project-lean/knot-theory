import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartCalibrationFamily
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverOverlapOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualReverseMixedOrientation
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas





/-- The exact ordered normal-first minor identity used to restrict the
original four-dimensional chart orientation to its actual boundary charts. -/
theorem normalFirstMatrix_det (A : Matrix (Fin 4) (Fin 4) ℝ)
    (ht : ∀ i : Fin 3, A 0 i.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ (0 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,ht,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]

theorem calibrated_boundary_minor_positive (cp cq a d : ℝ)
    (ha : 0 < a) (hp : 0 < cq*(a*d)*cp) : 0 < cq*d*cp := by
  have he : cq*(a*d)*cp = a*(cq*d*cp) := by ring
  have hh : 0 < a*(cq*d*cp) := he ▸ hp
  by_contra hn
  have hm := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hn)
  exact (not_lt_of_ge hm) hh

#print axioms normalFirstMatrix_det
#print axioms calibrated_boundary_minor_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
