import PD071056IntrinsicNaturalV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def intrinsicCompactExtension (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (K : CompactSupportIndex (TopCat.of U)) (q : ℕ) :
    supportCohomology (TopCat.of U) coeff K.val q ⟶
      supportCohomology Y coeff (imageCompactSupport Y U K).val q := by
  let := intrinsicRestriction_isIso Y U hU K q
  exact inv (intrinsicRestriction Y U K q)

theorem intrinsicCompactExtension_natural (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (K L : CompactSupportIndex (TopCat.of U)) (h : K ≤ L) (q : ℕ) :
    intrinsicCompactExtension Y U hU K q ≫ supportCohomologyMap coeff q (imageCompactSupport_mono Y U h) =
      supportCohomologyMap coeff q h ≫ intrinsicCompactExtension Y U hU L q := by
  let := intrinsicRestriction_isIso Y U hU K q
  let := intrinsicRestriction_isIso Y U hU L q
  unfold intrinsicCompactExtension
  apply (cancel_mono (intrinsicRestriction Y U L q)).mp
  rw [Category.assoc, intrinsicRestriction_natural, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- Actual open extension on compactly supported cohomology, descended from
inverse pair excision and the checked support naturality square. -/
def compactSupportExtension (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U) (q : ℕ) :
    compactSupportCohomology (TopCat.of U) coeff q →ₗ[ℚ] compactSupportCohomology Y coeff q := by
  let : DecidableEq (CompactSupportIndex Y) := supportIndexDecidableEq Y
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq (TopCat.of U)
  refine Module.DirectLimit.lift ℚ (CompactSupportIndex (TopCat.of U))
    (SupportStage (TopCat.of U) coeff q) (supportStageMap (TopCat.of U) coeff q)
    (fun K => (compactSupportOf Y coeff q (imageCompactSupport Y U K)).comp
      (intrinsicCompactExtension Y U hU K q).hom) ?_
  intro K L h x
  have e := congrArg (fun f : supportCohomology (TopCat.of U) coeff K.val q ⟶
      supportCohomology Y coeff (imageCompactSupport Y U L).val q => f.hom x)
    (intrinsicCompactExtension_natural Y U hU K L h q)
  change compactSupportOf Y coeff q (imageCompactSupport Y U L)
    ((intrinsicCompactExtension Y U hU L q).hom ((supportCohomologyMap coeff q h).hom x)) = _
  change (supportCohomologyMap coeff q (imageCompactSupport_mono Y U h)).hom
    ((intrinsicCompactExtension Y U hU K q).hom x) =
    (intrinsicCompactExtension Y U hU L q).hom ((supportCohomologyMap coeff q h).hom x) at e
  rw [← e]
  exact Module.DirectLimit.of_f
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
