import PD071056PairLimitMaps
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev pairLeftTransition (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :=
  reindexTransition (AmbientDiagramStage Y U q) (ambientDiagramTransition Y U q) (supportPairLeft Y U V)
abbrev pairRightTransition (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :=
  reindexTransition (AmbientDiagramStage Y V q) (ambientDiagramTransition Y V q) (supportPairRight Y U V)
abbrev pairFst (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    PairMiddleStage Y U V q p →ₗ[ℚ] AmbientDiagramStage Y U q p.1 := (biprod.fst : PairMiddleObject Y U V q p ⟶ supportCohomology Y coeff p.1.val.val q).hom
abbrev pairSnd (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    PairMiddleStage Y U V q p →ₗ[ℚ] AmbientDiagramStage Y V q p.2 := (biprod.snd : PairMiddleObject Y U V q p ⟶ supportCohomology Y coeff p.2.val.val q).hom
abbrev pairInl (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    AmbientDiagramStage Y U q p.1 →ₗ[ℚ] PairMiddleStage Y U V q p := (biprod.inl : supportCohomology Y coeff p.1.val.val q ⟶ PairMiddleObject Y U V q p).hom
abbrev pairInr (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    AmbientDiagramStage Y V q p.2 →ₗ[ℚ] PairMiddleStage Y U V q p := (biprod.inr : supportCohomology Y coeff p.2.val.val q ⟶ PairMiddleObject Y U V q p).hom

theorem pairFst_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    (pairFst Y U V q r).comp (pairMiddleTransition Y U V q p r h) =
      (pairLeftTransition Y U V q p r h).comp (pairFst Y U V q p) :=
  congrArg (fun f => f.hom) (biprod.map_fst (supportCohomologyMap coeff q h.1) (supportCohomologyMap coeff q h.2))
theorem pairSnd_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    (pairSnd Y U V q r).comp (pairMiddleTransition Y U V q p r h) =
      (pairRightTransition Y U V q p r h).comp (pairSnd Y U V q p) :=
  congrArg (fun f => f.hom) (biprod.map_snd (supportCohomologyMap coeff q h.1) (supportCohomologyMap coeff q h.2))
theorem pairInl_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    (pairInl Y U V q r).comp (pairLeftTransition Y U V q p r h) =
      (pairMiddleTransition Y U V q p r h).comp (pairInl Y U V q p) :=
  congrArg (fun f => f.hom) (biprod.inl_map (supportCohomologyMap coeff q h.1) (supportCohomologyMap coeff q h.2)).symm
theorem pairInr_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    (pairInr Y U V q r).comp (pairRightTransition Y U V q p r h) =
      (pairMiddleTransition Y U V q p r h).comp (pairInr Y U V q p) :=
  congrArg (fun f => f.hom) (biprod.inr_map (supportCohomologyMap coeff q h.1) (supportCohomologyMap coeff q h.2)).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
