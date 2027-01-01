import PD081057OrdinaryUnionAlignmentV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

/-- Original signed-row representatives compute the FIXED ordinary union
boundary. This is not a new boundary definition or an ambient target. -/
theorem actual_open_delta_representative (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : (actualOrdinarySmallRow X U V).X₃.cycles (q+1))
    (a : (actualOrdinarySmallRow X U V).X₂.X (q+1))
    (ha : ((actualOrdinarySmallRow X U V).g.f (q+1)).hom a =
      ((actualOrdinarySmallRow X U V).X₃.iCycles (q+1)).hom z)
    (b : (actualOrdinarySmallRow X U V).X₁.cycles q)
    (hb : ((actualOrdinarySmallRow X U V).f.f q).hom
      (((actualOrdinarySmallRow X U V).X₁.iCycles q).hom b) =
      ((actualOrdinarySmallRow X U V).X₂.d (q+1) q).hom a) :
    (actualOpenOrdinaryBoundary X U V hU hV q).hom
      ((actualAmbientSmallUnionHomologyIso X U V hU hV (q+1)).hom
        (((actualOrdinarySmallRow X U V).X₃.homologyπ (q+1)).hom z)) =
      ((actualOrdinarySmallRow X U V).X₁.homologyπ q).hom b := by
  have h := ConcreteCategory.congr_hom (actual_ordinary_union_alignment X U V hU hV q)
    (((actualOrdinarySmallRow X U V).X₃.homologyπ (q+1)).hom z)
  exact h.trans (actual_ordinary_delta_representative X U V q z a ha b hb)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
