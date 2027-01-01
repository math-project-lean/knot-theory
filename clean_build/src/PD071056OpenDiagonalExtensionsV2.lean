import PD071056DiagonalExtensionStages
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem pairLimit_diagonal_left_extension (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : pairInterLimit Y U V q) :
    pairLeftIntrinsicEquiv Y U V hU q (pairLimitFst Y U V q (pairLimitDiagonal Y U V q z)) =
      openSupportExtension Y (show U ∩ V ⊆ U from Set.inter_subset_left) (hU.inter hV) hU q
        (pairInterIntrinsicEquiv Y U V hU hV q z) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitFst,pairLimitDiagonal]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  exact (pairInterLeft_extension_stage Y U V hU hV q p x).symm

theorem pairLimit_diagonal_right_extension (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : pairInterLimit Y U V q) :
    pairRightIntrinsicEquiv Y U V hV q (pairLimitSnd Y U V q (pairLimitDiagonal Y U V q z)) =
      openSupportExtension Y (show U ∩ V ⊆ V from Set.inter_subset_right) (hU.inter hV) hV q
        (pairInterIntrinsicEquiv Y U V hU hV q z) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitSnd,pairLimitDiagonal]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  exact (pairInterRight_extension_stage Y U V hU hV q p x).symm

theorem openMVDiagonal_extensions (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y (U ∩ V) q) :
    openMVDiagonal Y U V hU hV q z =
      (openSupportExtension Y (show U ∩ V ⊆ U from Set.inter_subset_left) (hU.inter hV) hU q z,
       openSupportExtension Y (show U ∩ V ⊆ V from Set.inter_subset_right) (hU.inter hV) hV q z) := by
  apply Prod.ext
  · change pairLeftIntrinsicEquiv Y U V hU q (pairLimitFst Y U V q
      (pairLimitDiagonal Y U V q ((pairInterIntrinsicEquiv Y U V hU hV q).symm z))) = _
    rw [pairLimit_diagonal_left_extension Y U V hU hV q,LinearEquiv.apply_symm_apply]
  · change pairRightIntrinsicEquiv Y U V hV q (pairLimitSnd Y U V q
      (pairLimitDiagonal Y U V q ((pairInterIntrinsicEquiv Y U V hU hV q).symm z))) = _
    rw [pairLimit_diagonal_right_extension Y U V hU hV q,LinearEquiv.apply_symm_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
