import PD081057LocalCapZeroV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- An actual chain on U, not merely an ambient homology class, obtained from
original quotient exactness and the original supported AW cap. -/
theorem actual_local_cap_lift (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff)
    (c : ((TopCat.toSSet.obj Y).chainComplex coeff).X (p+q))
    (small : c ∈ LinearMap.range
      ((SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q)).hom) :
    ∃ v : ((TopCat.toSSet.obj (subsetPair Y U).left).chainComplex coeff).X q,
      ((qPush (subsetPair Y U).hom).f q).hom v =
        (PD01Data.actual.cap Y p q (pairπ (subsetPair Y Kᶜ) p ≫ a)).hom c := by
  exact (PD05.pairDegreeProjection_zero_iff
    (TopPair.toSSetPair.obj (subsetPair Y U)) q _).mp
      (actual_local_cap_quotient_zero Y K U p q a c small)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
