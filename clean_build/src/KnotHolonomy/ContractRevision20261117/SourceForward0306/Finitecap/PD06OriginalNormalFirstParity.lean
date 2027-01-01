import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OrderedPhysicalAxes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09OutwardCalibrationReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Matrix BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02
def normalFirstToLast : V 4 ≃L[ℝ] V 4 := tangentNormalSplit4.trans nativeDoubleFour
theorem normalFirstToLast_read (z : V 4) :
    normalFirstToLast z = WithLp.toLp 2 ![z 1,z 2,z 3,z 0] := by ext i;fin_cases i <;> rfl
private theorem orderedDet4 (L : V 4 →L[ℝ] V 4) :
    (Matrix.det (fun i j : Fin 4 => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i)) = L.det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hh := LinearMap.det_toMatrix b L.toLinearMap
  rw [←show LinearMap.det L.toLinearMap = L.det from rfl,←hh]
  congr 1;ext i j
  simp [LinearMap.toMatrix_apply,b,OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
theorem normalFirstToLast_det : normalFirstToLast.toContinuousLinearMap.det = -1 := by
  rw [←orderedDet4]
  let P : Matrix (Fin 4) (Fin 4) ℝ := !![0,1,0,0;0,0,1,0;0,0,0,1;1,0,0,0]
  have eq : (fun i j : Fin 4 => normalFirstToLast (EuclideanSpace.basisFun (Fin 4) ℝ j) i) = P := by
    ext i j;rw [normalFirstToLast_read]
    fin_cases i <;> fin_cases j <;> norm_num [P,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  change Matrix.det (fun i j : Fin 4 => normalFirstToLast (EuclideanSpace.basisFun (Fin 4) ℝ j) i) = -1
  rw [eq]
  norm_num [P,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove,Matrix.submatrix]
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
theorem originalOutward_vs_seam (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (p : actualBoundary x d n hn) (u : Fin 3 → ℝ) :
    SC09.outwardBoundarySign x d n hn p u = - actualDoubleGeneratorCalibration x d n hn (.inr p) (u,0) := rfl
#print axioms normalFirstToLast_det
#print axioms originalOutward_vs_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
