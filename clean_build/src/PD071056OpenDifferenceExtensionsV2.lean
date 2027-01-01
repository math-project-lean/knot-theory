import PD071056DifferenceExtensionStages
import PD071056OpenDiagonalExtensionsV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem pairLimit_difference_left_extension (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : pairLeftLimit Y U V q) :
    pairUnionIntrinsicEquiv Y U V hU hV q (pairLimitDifference Y U V q (pairLimitInl Y U V q z)) =
      (openSupportExtension Y (show U ⊆ U ∪ V from Set.subset_union_left) hU (hU.union hV) q
        (pairLeftIntrinsicEquiv Y U V hU q z)) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitDifference,pairLimitInl]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  exact pairLeftUnion_extension_stage Y U V hU hV q p x

theorem pairLimit_difference_right_extension (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : pairRightLimit Y U V q) :
    pairUnionIntrinsicEquiv Y U V hU hV q (pairLimitDifference Y U V q (pairLimitInr Y U V q z)) =
      -(openSupportExtension Y (show V ⊆ U ∪ V from Set.subset_union_right) hV (hU.union hV) q
        (pairRightIntrinsicEquiv Y U V hV q z)) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitDifference,pairLimitInr]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  exact pairRightUnion_extension_stage Y U V hU hV q p x

theorem openMVDifference_extensions (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (z : OpenCompactH Y U q × OpenCompactH Y V q) :
    openMVDifference Y U V hU hV q z =
      openSupportExtension Y (show U ⊆ U ∪ V from Set.subset_union_left) hU (hU.union hV) q z.1 -
      openSupportExtension Y (show V ⊆ U ∪ V from Set.subset_union_right) hV (hU.union hV) q z.2 := by
  change pairUnionIntrinsicEquiv Y U V hU hV q
    (pairLimitDifference Y U V q
      (pairLimitInl Y U V q ((pairLeftIntrinsicEquiv Y U V hU q).symm z.1) +
       pairLimitInr Y U V q ((pairRightIntrinsicEquiv Y U V hV q).symm z.2))) = _
  rw [map_add,map_add,pairLimit_difference_left_extension Y U V hU hV q,
    pairLimit_difference_right_extension Y U V hU hV q,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact (sub_eq_add_neg _ _).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
