import PD081057ActualDeltaLift
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG08.CurrentMVShortExact

theorem actual_target_coefficient : DG01.coeff =
    KnotHolonomy.Geometry.SurfaceHomology.rationalCoefficient.{0} := rfl

abbrev actualOrdinarySmallRow (X : TopCat.{0}) (U V : Set X) :=
  signedPushoutComplex (currentSmallCoverChainPushout U V).toCommSq

theorem actual_ordinary_small_exact (X : TopCat.{0}) (U V : Set X) :
    (actualOrdinarySmallRow X U V).ShortExact :=
  currentSmallCoverChainShortExact U V

/-- The actual original signed ordinary small-cover row, not the compact-support
homology row. The supplied representative equations retain its literal signs. -/
theorem actual_ordinary_delta_representative (X : TopCat.{0}) (U V : Set X)
    (q : ℕ) (z : (actualOrdinarySmallRow X U V).X₃.cycles (q+1))
    (a : (actualOrdinarySmallRow X U V).X₂.X (q+1))
    (ha : ((actualOrdinarySmallRow X U V).g.f (q+1)).hom a =
      ((actualOrdinarySmallRow X U V).X₃.iCycles (q+1)).hom z)
    (b : (actualOrdinarySmallRow X U V).X₁.cycles q)
    (hb : ((actualOrdinarySmallRow X U V).f.f q).hom
      (((actualOrdinarySmallRow X U V).X₁.iCycles q).hom b) =
      ((actualOrdinarySmallRow X U V).X₂.d (q+1) q).hom a) :
    ((actual_ordinary_small_exact X U V).δ (q+1) q (by simp)).hom
      (((actualOrdinarySmallRow X U V).X₃.homologyπ (q+1)).hom z) =
      ((actualOrdinarySmallRow X U V).X₁.homologyπ q).hom b :=
  (actual_ordinary_small_exact X U V).moduleCat_δ_homologyπ
    (q+1) q (by simp) z a ha b hb
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
