import PD071056OpenMVMapsV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem openMV_middle_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (z : OpenCompactH Y U q × OpenCompactH Y V q) (hz : openMVDifference Y U V hU hV q z = 0) :
    ∃ w : OpenCompactH Y (U ∩ V) q, openMVDiagonal Y U V hU hV q w = z := by
  have he : pairLimitDifference Y U V q ((pairMiddleIntrinsicEquiv Y U V hU hV q).symm z) = 0 := by
    apply (pairUnionIntrinsicEquiv Y U V hU hV q).injective
    rw [map_zero]
    exact hz
  obtain ⟨w,hw⟩ := pairLimit_middle_kernel Y U V q _ he
  refine ⟨pairInterIntrinsicEquiv Y U V hU hV q w,?_⟩
  change pairMiddleIntrinsicEquiv Y U V hU hV q
    (pairLimitDiagonal Y U V q ((pairInterIntrinsicEquiv Y U V hU hV q).symm
      (pairInterIntrinsicEquiv Y U V hU hV q w))) = z
  rw [LinearEquiv.symm_apply_apply,hw,LinearEquiv.apply_symm_apply]

theorem openMV_union_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (z : OpenCompactH Y (U ∪ V) q) (hz : openMVBoundary Y U V hU hV q z = 0) :
    ∃ w : OpenCompactH Y U q × OpenCompactH Y V q, openMVDifference Y U V hU hV q w = z := by
  have he : pairLimitBoundary Y U V q ((pairUnionIntrinsicEquiv Y U V hU hV q).symm z) = 0 := by
    apply (pairInterIntrinsicEquiv Y U V hU hV (q+1)).injective
    rw [map_zero]
    exact hz
  obtain ⟨w,hw⟩ := pairLimit_union_kernel Y U V q _ he
  refine ⟨pairMiddleIntrinsicEquiv Y U V hU hV q w,?_⟩
  change pairUnionIntrinsicEquiv Y U V hU hV q
    (pairLimitDifference Y U V q ((pairMiddleIntrinsicEquiv Y U V hU hV q).symm
      (pairMiddleIntrinsicEquiv Y U V hU hV q w))) = z
  rw [LinearEquiv.symm_apply_apply,hw,LinearEquiv.apply_symm_apply]

theorem openMV_inter_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (z : OpenCompactH Y (U ∩ V) (q+1)) (hz : openMVDiagonal Y U V hU hV (q+1) z = 0) :
    ∃ w : OpenCompactH Y (U ∪ V) q, openMVBoundary Y U V hU hV q w = z := by
  have he : pairLimitDiagonal Y U V (q+1) ((pairInterIntrinsicEquiv Y U V hU hV (q+1)).symm z) = 0 := by
    apply (pairMiddleIntrinsicEquiv Y U V hU hV (q+1)).injective
    rw [map_zero]
    exact hz
  obtain ⟨w,hw⟩ := pairLimit_inter_kernel Y U V q _ he
  refine ⟨pairUnionIntrinsicEquiv Y U V hU hV q w,?_⟩
  change pairInterIntrinsicEquiv Y U V hU hV (q+1)
    (pairLimitBoundary Y U V q ((pairUnionIntrinsicEquiv Y U V hU hV q).symm
      (pairUnionIntrinsicEquiv Y U V hU hV q w))) = z
  rw [LinearEquiv.symm_apply_apply,hw,LinearEquiv.apply_symm_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
