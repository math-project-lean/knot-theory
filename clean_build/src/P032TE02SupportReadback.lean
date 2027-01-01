import P032TE02CapPairing

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057 PD11

theorem homeoSupportStage_forget {X Y : TopCat.{0}} (e : X ≃ₜ Y) (q : ℕ)
    (K : CompactSupportIndex X) (a : SupportStage X coeff q K) :
    (supportForget Y (homeoSupportIndex e K).val q).hom (homeoSupportStageEquiv e q K a) =
      (TopCat.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (TopCat.isoOfHomeo e).inv q).hom ((supportForget X K.val q).hom a) := by
  exact ConcreteCategory.congr_hom
    (TopPair.singularCohomologyπ_naturality (homeoSupportPairIso e K).inv q).symm a

theorem compactHomeomorph_forget {X Y : TopCat.{0}} (e : X ≃ₜ Y) (q : ℕ)
    (z : compactSupportCohomology X coeff q) :
    compactSupportForget Y q (compactHomeomorph e q z) =
      (TopCat.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (TopCat.isoOfHomeo e).inv q).hom (compactSupportForget X q z) := by
  obtain ⟨K,a,rfl⟩ := PD07Data.actual.representative X coeff q z
  rw [compactHomeomorph_of,compactSupportForget_of,compactSupportForget_of]
  exact homeoSupportStage_forget e q K a

def univCohomologyEquiv (Y : TopCat.{0}) (q : ℕ) :
    TopCat.singularCohomology coeff ℚ coeff Y q ≃ₗ[ℚ]
      TopCat.singularCohomology coeff ℚ coeff (TopCat.of (univ : Set Y)) q :=
  ((HomologicalComplex.homologyFunctor _ _ q).mapIso
    ((TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).mapIso
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).mapIso
        (TopCat.isoOfHomeo (X:=TopCat.of (univ : Set Y)) (Y:=Y)
          (Homeomorph.Set.univ Y))).op))).toLinearEquiv

theorem univCohomologyEquiv_map (Y : TopCat.{0}) (q : ℕ) :
    (univCohomologyEquiv Y q).toLinearMap =
      (TopCat.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (openInclusion Y univ) q).hom := rfl

theorem ordinaryToFullOpenCompact_forget (Y : TopCat.{0}) [CompactSpace Y] (q : ℕ)
    (a : TopCat.singularCohomology coeff ℚ coeff Y q) :
    compactSupportForget (TopCat.of (univ : Set Y)) q (ordinaryToFullOpenCompact Y q a) =
      univCohomologyEquiv Y q a := by
  let z := (closedCompactForgetEquiv Y q).symm a
  have h := compactHomeomorph_forget
    (X:=Y) (Y:=TopCat.of (univ : Set Y)) (Homeomorph.Set.univ Y).symm q z
  have hz : compactSupportForget Y q z = a :=
    (closedCompactForgetEquiv Y q).apply_symm_apply a
  rw [hz] at h
  exact h

/-- The extended support class is exactly the original ordinary class,
as read through the full-open inclusion. -/
theorem ordinary_support_extension_class (Y : TopCat.{0}) [T2Space Y] [CompactSpace Y]
    (q : ℕ) (K : CompactSupportIndex (TopCat.of (univ : Set Y)))
    (a : SupportStage (TopCat.of (univ : Set Y)) coeff q K) :
    (supportForget Y (imageCompactSupport Y univ K).val q).hom
        ((intrinsicCompactExtension Y univ isOpen_univ K q).hom a) =
      (ordinaryToFullOpenCompact Y q).symm
        (compactSupportOf (TopCat.of (univ : Set Y)) coeff q K a) := by
  apply (univCohomologyEquiv Y q).injective
  have he := ConcreteCategory.congr_hom
    (intrinsicCompactExtension_forget Y univ isOpen_univ K q) a
  have hf := ordinaryToFullOpenCompact_forget Y q
    ((ordinaryToFullOpenCompact Y q).symm
      (compactSupportOf (TopCat.of (univ : Set Y)) coeff q K a))
  rw [(ordinaryToFullOpenCompact Y q).apply_symm_apply,compactSupportForget_of] at hf
  exact he.trans hf

#print axioms compactHomeomorph_forget
#print axioms ordinary_support_extension_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
