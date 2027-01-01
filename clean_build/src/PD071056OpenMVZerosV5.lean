import PD071056OpenMVWitnessesV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem openMV_zero_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V)
    (z : OpenCompactH Y (U ∩ V) 0) (hz : openMVDiagonal Y U V hU hV 0 z = 0) : z = 0 := by
  have he : pairLimitDiagonal Y U V 0 ((pairInterIntrinsicEquiv Y U V hU hV 0).symm z) = 0 := by
    apply (pairMiddleIntrinsicEquiv Y U V hU hV 0).injective
    rw [map_zero]
    exact hz
  have h := pairLimit_zero_kernel Y U V _ he
  apply (pairInterIntrinsicEquiv Y U V hU hV 0).symm.injective
  rw [map_zero]
  exact h

theorem openMV_diagonal_difference (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y (U ∩ V) q) :
    openMVDifference Y U V hU hV q (openMVDiagonal Y U V hU hV q z) = 0 := by
  have h := LinearMap.congr_fun (pairLimit_diagonal_difference Y U V q)
    ((pairInterIntrinsicEquiv Y U V hU hV q).symm z)
  change pairLimitDifference Y U V q (pairLimitDiagonal Y U V q
    ((pairInterIntrinsicEquiv Y U V hU hV q).symm z)) = 0 at h
  change pairUnionIntrinsicEquiv Y U V hU hV q
    (pairLimitDifference Y U V q ((pairMiddleIntrinsicEquiv Y U V hU hV q).symm
      (pairMiddleIntrinsicEquiv Y U V hU hV q
        (pairLimitDiagonal Y U V q ((pairInterIntrinsicEquiv Y U V hU hV q).symm z))))) = 0
  rw [LinearEquiv.symm_apply_apply,h,map_zero]

theorem openMV_difference_boundary (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y U q × OpenCompactH Y V q) :
    openMVBoundary Y U V hU hV q (openMVDifference Y U V hU hV q z) = 0 := by
  have h := LinearMap.congr_fun (pairLimit_difference_boundary Y U V q)
    ((pairMiddleIntrinsicEquiv Y U V hU hV q).symm z)
  change pairLimitBoundary Y U V q (pairLimitDifference Y U V q
    ((pairMiddleIntrinsicEquiv Y U V hU hV q).symm z)) = 0 at h
  change pairInterIntrinsicEquiv Y U V hU hV (q+1)
    (pairLimitBoundary Y U V q ((pairUnionIntrinsicEquiv Y U V hU hV q).symm
      (pairUnionIntrinsicEquiv Y U V hU hV q
        (pairLimitDifference Y U V q ((pairMiddleIntrinsicEquiv Y U V hU hV q).symm z))))) = 0
  rw [LinearEquiv.symm_apply_apply,h,map_zero]

theorem openMV_boundary_diagonal (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y (U ∪ V) q) :
    openMVDiagonal Y U V hU hV (q+1) (openMVBoundary Y U V hU hV q z) = 0 := by
  have h := LinearMap.congr_fun (pairLimit_boundary_diagonal Y U V q)
    ((pairUnionIntrinsicEquiv Y U V hU hV q).symm z)
  change pairLimitDiagonal Y U V (q+1) (pairLimitBoundary Y U V q
    ((pairUnionIntrinsicEquiv Y U V hU hV q).symm z)) = 0 at h
  change pairMiddleIntrinsicEquiv Y U V hU hV (q+1)
    (pairLimitDiagonal Y U V (q+1) ((pairInterIntrinsicEquiv Y U V hU hV (q+1)).symm
      (pairInterIntrinsicEquiv Y U V hU hV (q+1)
        (pairLimitBoundary Y U V q ((pairUnionIntrinsicEquiv Y U V hU hV q).symm z))))) = 0
  rw [LinearEquiv.symm_apply_apply,h,map_zero]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
