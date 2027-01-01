import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleRawCalibration
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace




theorem actualDoubleInterior_same_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p q : CapFilledCarrier x d n) :
    let C := actualDoubleInteriorChart x d n hn side p
    let D := actualDoubleInteriorChart x d n hn side q
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      0 < actualDoubleRawInteriorCalibration x d n side q (D (C.symm u)) *
        (fderiv ℝ (fun w => D (C.symm w)) u).toLinearMap.det *
        actualDoubleRawInteriorCalibration x d n side p u := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let C := actualDoubleInteriorChart x d n hn side p
  let D := actualDoubleInteriorChart x d n hn side q
  let T := (capFilledChartAt x d n hn p).symm.trans (capFilledChartAt x d n hn q)
  dsimp only
  intro u hu
  let v := tangentNormalSplit4.symm u
  let z := I.symm v
  let a := actualFilledCoordinateCalibration x d n q (T z)
  let b := actualFilledCoordinateCalibration x d n p z
  let J := (fderiv ℝ (actualOriginalEuclideanTransition x d n hn p q) v).toLinearMap.det
  let s : ℝ := if side then 1 else -1
  have hr := actualDoubleInterior_same_original_readback x d n hn side p q u hu
  have hvrange : v ∈ range I := ⟨⟨v,(show 0 < v.ofLp 0 from hu.1.2.2).le⟩,rfl⟩
  have hcoord : z.val = v := I.right_inv hvrange
  have hp := actualOriginalInteriorTransition_canonical_positive x d n hn p q z hr.1 hr.2.1
  have hnum := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => a *
    (fderiv ℝ (actualOriginalEuclideanTransition x d n hn p q) y).toLinearMap.det * b) hcoord
  have hpos : 0 < a * J * b := lt_of_lt_of_eq hp hnum
  have hout : actualDoubleRawInteriorCalibration x d n side q (D (C.symm u)) = s * a := by
    rw [hr.2.2]
    unfold actualDoubleRawInteriorCalibration
    rw [tangentNormalSplit4.symm_apply_apply]
    change s * actualFilledCoordinateCalibration x d n q (I.symm (I (T z))) = s * a
    rw [I.left_inv]
  have hin : actualDoubleRawInteriorCalibration x d n side p u = s * b := rfl
  have hdet := actualDoubleInterior_same_det x d n hn side p q u hu
  rw [hout,hin,hdet]
  have hs : s ^ 2 = 1 := by cases side <;> norm_num [s]
  have heq : (s * a) * J * (s * b) = a * J * b := by
    calc
      (s * a) * J * (s * b) = s ^ 2 * (a * J * b) := by ring
      _ = a * J * b := by rw [hs,one_mul]
  exact lt_of_lt_of_eq hpos heq.symm

/-- Opposite-copy interior domains are actually disjoint; no orientation
condition is silently imposed on a nonexistent overlap. -/
theorem actualDoubleInterior_all_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side other : Bool) (p q : CapFilledCarrier x d n) :
    let C := actualDoubleInteriorChart x d n hn side p
    let D := actualDoubleInteriorChart x d n hn other q
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      0 < actualDoubleRawInteriorCalibration x d n other q (D (C.symm u)) *
        (fderiv ℝ (fun w => D (C.symm w)) u).toLinearMap.det *
        actualDoubleRawInteriorCalibration x d n side p u := by
  by_cases he : side = other
  · subst other
    exact actualDoubleInterior_same_calibrated_positive x d n hn side p q
  · dsimp only
    intro u hu
    exact False.elim ((Set.disjoint_left.mp
      (actualDoubleInteriorChart_different_disjoint x d n hn side other he p q))
      ((actualDoubleInteriorChart x d n hn side p).map_target hu.1) hu.2)

#print axioms actualDoubleInterior_same_calibrated_positive
#print axioms actualDoubleInterior_all_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
