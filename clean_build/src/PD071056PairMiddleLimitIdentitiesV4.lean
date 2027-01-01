import PD071056PairMiddleLimitComponentsV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem pairLimit_fst_inl (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : pairLeftLimit Y U V q) :
    pairLimitFst Y U V q (pairLimitInl Y U V q z) = z := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitFst,pairLimitInl]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  have h : pairFst Y U V q p (pairInl Y U V q p x) = x :=
    congrArg (fun f : supportCohomology Y coeff p.1.val.val q ⟶ supportCohomology Y coeff p.1.val.val q => f.hom x) (biprod.inl_fst)
  exact congrArg (Module.DirectLimit.of ℚ (SupportPairIndex Y U V) (fun p => AmbientDiagramStage Y U q ((supportPairLeft Y U V) p)) (pairLeftTransition Y U V q) p) h

theorem pairLimit_snd_inr (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : pairRightLimit Y U V q) :
    pairLimitSnd Y U V q (pairLimitInr Y U V q z) = z := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitSnd,pairLimitInr]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  have h : pairSnd Y U V q p (pairInr Y U V q p x) = x :=
    congrArg (fun f : supportCohomology Y coeff p.2.val.val q ⟶ supportCohomology Y coeff p.2.val.val q => f.hom x) (biprod.inr_snd)
  exact congrArg (Module.DirectLimit.of ℚ (SupportPairIndex Y U V) (fun p => AmbientDiagramStage Y V q ((supportPairRight Y U V) p)) (pairRightTransition Y U V q) p) h

theorem pairLimit_fst_inr (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : pairRightLimit Y U V q) :
    pairLimitFst Y U V q (pairLimitInr Y U V q z) = 0 := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitFst,pairLimitInr]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  have h : pairFst Y U V q p (pairInr Y U V q p x) = 0 :=
    congrArg (fun f : supportCohomology Y coeff p.2.val.val q ⟶ supportCohomology Y coeff p.1.val.val q => f.hom x) (biprod.inr_fst)
  exact (congrArg (Module.DirectLimit.of ℚ (SupportPairIndex Y U V) (fun p => AmbientDiagramStage Y U q ((supportPairLeft Y U V) p)) (pairLeftTransition Y U V q) p) h).trans (map_zero _)

theorem pairLimit_snd_inl (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : pairLeftLimit Y U V q) :
    pairLimitSnd Y U V q (pairLimitInl Y U V q z) = 0 := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitSnd,pairLimitInl]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  have h : pairSnd Y U V q p (pairInl Y U V q p x) = 0 :=
    congrArg (fun f : supportCohomology Y coeff p.1.val.val q ⟶ supportCohomology Y coeff p.2.val.val q => f.hom x) (biprod.inl_snd)
  exact (congrArg (Module.DirectLimit.of ℚ (SupportPairIndex Y U V) (fun p => AmbientDiagramStage Y V q ((supportPairRight Y U V) p)) (pairRightTransition Y U V q) p) h).trans (map_zero _)

theorem pairLimit_total (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : pairMiddleLimit Y U V q) :
    pairLimitInl Y U V q (pairLimitFst Y U V q z) +
      pairLimitInr Y U V q (pairLimitSnd Y U V q z) = z := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  obtain ⟨p,x,rfl⟩ := Module.DirectLimit.exists_of z
  dsimp only [pairLimitFst,pairLimitSnd,pairLimitInl,pairLimitInr]
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of,
    Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of,← map_add]
  have h : pairInl Y U V q p (pairFst Y U V q p x) +
      pairInr Y U V q p (pairSnd Y U V q p x) = x :=
    congrArg (fun f : PairMiddleObject Y U V q p ⟶ PairMiddleObject Y U V q p => f.hom x) biprod.total
  exact congrArg (Module.DirectLimit.of ℚ (SupportPairIndex Y U V) (PairMiddleStage Y U V q) (pairMiddleTransition Y U V q) p) h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
