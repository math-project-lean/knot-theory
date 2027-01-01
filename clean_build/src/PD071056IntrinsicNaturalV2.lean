import PD071056IntrinsicCore
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem intrinsicRestriction_natural (Y : TopCat.{0}) (U : Set Y)
    (K L : CompactSupportIndex (TopCat.of U)) (h : K ≤ L) (q : ℕ) :
    supportCohomologyMap coeff q (imageCompactSupport_mono Y U h) ≫ intrinsicRestriction Y U L q =
      intrinsicRestriction Y U K q ≫ supportCohomologyMap coeff q h := by
  unfold intrinsicRestriction
  have hn := support_restriction_natural (Y:=Y) coeff U (imageCompactSupport_mono Y U h) q
  rw [← Category.assoc, hn, Category.assoc, localSupportCohomologyMap_eq]
  have hc : supportCohomologyMap coeff q (preimage_mono (imageCompactSupport_mono Y U h)) ≫
      (intrinsicSupportCast Y U L q).hom =
      (intrinsicSupportCast Y U K q).hom ≫ supportCohomologyMap coeff q h :=
    support_map_cast coeff q (imageCompactSupport_preimage Y U K)
      (imageCompactSupport_preimage Y U L)
      (preimage_mono (imageCompactSupport_mono Y U h)) h
  rw [hc]
  exact (Category.assoc _ _ _).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
