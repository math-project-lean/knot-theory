import PD081057OriginalJointV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open PD07Reentry1056

/-- Independent cohomological involution on the actual intrinsic supported middle.
No homological object or middle-map identification is substituted here. -/
def cohomologyMiddleS (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    (OpenCompactH Y U q × OpenCompactH Y V q) ≃ₗ[ℚ]
      (OpenCompactH Y U q × OpenCompactH Y V q) :=
  (LinearEquiv.refl ℚ (OpenCompactH Y U q)).prodCongr (LinearEquiv.neg ℚ)

theorem cohomologyMiddleS_apply (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : OpenCompactH Y U q × OpenCompactH Y V q) : cohomologyMiddleS Y U V q z = (z.1,-z.2) := rfl

theorem cohomologyMiddleS_involutive (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : OpenCompactH Y U q × OpenCompactH Y V q) :
    cohomologyMiddleS Y U V q (cohomologyMiddleS Y U V q z) = z := by
  rw [cohomologyMiddleS_apply,cohomologyMiddleS_apply,neg_neg]

theorem actual_cohomology_first_conjugation (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (z : OpenCompactH Y (U ∩ V) q) :
    cohomologyMiddleS Y U V q (openMVDiagonal Y U V hU hV q z) =
      (openSupportExtension Y (show U ∩ V ⊆ U from Set.inter_subset_left) (hU.inter hV) hU q z,
       -openSupportExtension Y (show U ∩ V ⊆ V from Set.inter_subset_right) (hU.inter hV) hV q z) := by
  rw [PD07Data.actual.diagonal_components Y U V hU hV q,cohomologyMiddleS_apply]

theorem actual_cohomology_second_conjugation (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (z : OpenCompactH Y U q × OpenCompactH Y V q) :
    openMVDifference Y U V hU hV q (cohomologyMiddleS Y U V q z) =
      openSupportExtension Y (show U ⊆ U ∪ V from Set.subset_union_left) hU (hU.union hV) q z.1 +
      openSupportExtension Y (show V ⊆ U ∪ V from Set.subset_union_right) hV (hU.union hV) q z.2 := by
  rw [PD07Data.actual.difference_components Y U V hU hV q,cohomologyMiddleS_apply]
  change _ - openSupportExtension Y (show V ⊆ U ∪ V from Set.subset_union_right) hV (hU.union hV) q (-z.2) = _
  rw [map_neg,sub_neg_eq_add]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
