import PD071056IntrinsicExtensionV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem compactSupportExtension_of (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) (x : SupportStage (TopCat.of U) coeff q K) :
    compactSupportExtension Y U hU q (compactSupportOf (TopCat.of U) coeff q K x) =
      compactSupportOf Y coeff q (imageCompactSupport Y U K)
        ((intrinsicCompactExtension Y U hU K q).hom x) := by
  simp [compactSupportExtension, compactSupportOf]

theorem intrinsic_extension_restrict (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (K : CompactSupportIndex (TopCat.of U)) (q : ℕ) :
    intrinsicCompactExtension Y U hU K q ≫ intrinsicRestriction Y U K q = 𝟙 _ := by
  let := intrinsicRestriction_isIso Y U hU K q
  exact IsIso.inv_hom_id _

theorem intrinsic_restrict_extension (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (K : CompactSupportIndex (TopCat.of U)) (q : ℕ) :
    intrinsicRestriction Y U K q ≫ intrinsicCompactExtension Y U hU K q = 𝟙 _ := by
  let := intrinsicRestriction_isIso Y U hU K q
  exact IsIso.hom_inv_id _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
