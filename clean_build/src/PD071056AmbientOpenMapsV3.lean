import PD071056AmbientOpenSystemV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def ambientOpenRestriction (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :
    ambientOpenCohomology Y U q →ₗ[ℚ] compactSupportCohomology (TopCat.of U) coeff q := by
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  refine Module.DirectLimit.lift ℚ (CompactSupportIndex (TopCat.of U))
    (AmbientOpenStage Y U q) (ambientOpenStageMap Y U q)
    (fun K => (compactSupportOf (TopCat.of U) coeff q K).comp
      (intrinsicRestriction Y U K q).hom) ?_
  intro K L h x
  have e := congrArg (fun f : supportCohomology Y coeff (imageCompactSupport Y U K).val q ⟶
      supportCohomology (TopCat.of U) coeff L.val q => f.hom x)
    (intrinsicRestriction_natural Y U K L h q)
  change compactSupportOf (TopCat.of U) coeff q L
    ((intrinsicRestriction Y U L q).hom ((supportCohomologyMap coeff q
      (imageCompactSupport_mono Y U h)).hom x)) = _
  change (intrinsicRestriction Y U L q).hom ((supportCohomologyMap coeff q
      (imageCompactSupport_mono Y U h)).hom x) =
    (supportCohomologyMap coeff q h).hom ((intrinsicRestriction Y U K q).hom x) at e
  rw [e]
  exact Module.DirectLimit.of_f (hij:=h)

def intrinsicToAmbientOpen (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U) (q : ℕ) :
    compactSupportCohomology (TopCat.of U) coeff q →ₗ[ℚ] ambientOpenCohomology Y U q := by
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  refine Module.DirectLimit.lift ℚ (CompactSupportIndex (TopCat.of U))
    (SupportStage (TopCat.of U) coeff q) (supportStageMap (TopCat.of U) coeff q)
    (fun K => (ambientOpenOf Y U q K).comp (intrinsicCompactExtension Y U hU K q).hom) ?_
  intro K L h x
  have e := congrArg (fun f : supportCohomology (TopCat.of U) coeff K.val q ⟶
      supportCohomology Y coeff (imageCompactSupport Y U L).val q => f.hom x)
    (intrinsicCompactExtension_natural Y U hU K L h q)
  change ambientOpenOf Y U q L
    ((intrinsicCompactExtension Y U hU L q).hom ((supportCohomologyMap coeff q h).hom x)) = _
  change (supportCohomologyMap coeff q (imageCompactSupport_mono Y U h)).hom
    ((intrinsicCompactExtension Y U hU K q).hom x) =
    (intrinsicCompactExtension Y U hU L q).hom ((supportCohomologyMap coeff q h).hom x) at e
  rw [← e]
  exact Module.DirectLimit.of_f (hij:=h)

theorem ambientOpenRestriction_of (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) (x : AmbientOpenStage Y U q K) :
    ambientOpenRestriction Y U q (ambientOpenOf Y U q K x) =
      compactSupportOf (TopCat.of U) coeff q K ((intrinsicRestriction Y U K q).hom x) := by
  simp [ambientOpenRestriction,ambientOpenOf]

theorem intrinsicToAmbientOpen_of (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) (x : SupportStage (TopCat.of U) coeff q K) :
    intrinsicToAmbientOpen Y U hU q (compactSupportOf (TopCat.of U) coeff q K x) =
      ambientOpenOf Y U q K ((intrinsicCompactExtension Y U hU K q).hom x) := by
  simp [intrinsicToAmbientOpen,compactSupportOf]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
