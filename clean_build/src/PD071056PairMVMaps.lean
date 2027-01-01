import PD071056PairSignedNaturalityV2
import PD071056PairEndpointLimitsV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev pairInterTransition (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) :=
  reindexTransition (AmbientDiagramStage Y (U ∩ V) q) (ambientDiagramTransition Y (U ∩ V) q)
    (supportPairInter Y U V)
abbrev pairUnionTransition (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :=
  reindexTransition (AmbientDiagramStage Y (U ∪ V) q) (ambientDiagramTransition Y (U ∪ V) q)
    (supportPairUnion Y U V)
abbrev pairDiagonal (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :=
  (supportCohomologyDiagonal p.1.val.val p.2.val.val q).hom
abbrev pairDifference (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :=
  (supportCohomologyDifference p.1.val.val p.2.val.val q).hom
abbrev pairBoundary (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :=
  (supportCohomologyBoundary p.1.val.val p.2.val.val p.1.val.property.isClosed p.2.val.property.isClosed q).hom

theorem pairDiagonal_natural (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    (pairDiagonal Y U V q r).comp (pairInterTransition Y U V q p r h) =
      (pairMiddleTransition Y U V q p r h).comp (pairDiagonal Y U V q p) := by
  exact congrArg (fun f => f.hom) (pair_diagonal_natural Y U V q p r h)

theorem pairDifference_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    (pairDifference Y U V q r).comp (pairMiddleTransition Y U V q p r h) =
      (pairUnionTransition Y U V q p r h).comp (pairDifference Y U V q p) := by
  exact congrArg (fun f => f.hom) (pair_difference_natural Y U V q p r h)

theorem pairBoundary_natural (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    (pairBoundary Y U V q r).comp (pairUnionTransition Y U V q p r h) =
      (pairInterTransition Y U V (q+1) p r h).comp (pairBoundary Y U V q p) := by
  exact congrArg (fun f => f.hom) (supportCohomologyBoundary_natural h.1 h.2
    p.1.val.property.isClosed p.2.val.property.isClosed r.1.val.property.isClosed r.2.val.property.isClosed q).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
