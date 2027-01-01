import PD071056IntrinsicSupport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem support_map_cast {Y : TopCat.{0}} (M : ModuleCat.{0} ℚ) (q : ℕ)
    {K K' L L' : Set Y} (eK : K = K') (eL : L = L') (h : K ⊆ L) (h' : K' ⊆ L') :
    supportCohomologyMap M q h ≫ eqToHom (congrArg (fun s => supportCohomology Y M s q) eL) =
    eqToHom (congrArg (fun s => supportCohomology Y M s q) eK) ≫ supportCohomologyMap M q h' := by
  subst K'
  subst L'
  simp

def intrinsicSupportCast (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) (q : ℕ) :
    (TopPair.interPair U (imageCompactSupport Y U K).valᶜ).singularCohomology coeff ℚ coeff q ≅
      supportCohomology (TopCat.of U) coeff K.val q :=
  eqToIso (congrArg (fun s => supportCohomology (TopCat.of U) coeff s q)
    (imageCompactSupport_preimage Y U K))

def intrinsicRestriction (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) (q : ℕ) :
    supportCohomology Y coeff (imageCompactSupport Y U K).val q ⟶
      supportCohomology (TopCat.of U) coeff K.val q :=
  TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
    (TopPair.excisionMap U (imageCompactSupport Y U K).valᶜ) q ≫
      (intrinsicSupportCast Y U K q).hom

theorem intrinsicRestriction_isIso (Y : TopCat.{0}) [T2Space Y] (U : Set Y)
    (hU : IsOpen U) (K : CompactSupportIndex (TopCat.of U)) (q : ℕ) :
    IsIso (intrinsicRestriction Y U K q) := by
  let := rational_support_restriction_isIso hU (imageCompactSupport Y U K).property.isClosed
    (imageCompactSupport_subset Y U K) q
  unfold intrinsicRestriction
  infer_instance

theorem localSupportCohomologyMap_eq {Y : TopCat.{0}} (U : Set Y)
    {K L : Set Y} (h : K ⊆ L) (q : ℕ) :
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) (localSupportPairMap U h) q =
      supportCohomologyMap (Y:=TopCat.of U) coeff q (preimage_mono h) := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
