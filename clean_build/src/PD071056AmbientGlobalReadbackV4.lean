import PD071056AmbientOpenEquivalenceV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def ambientOpenToGlobal (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :
    ambientOpenCohomology Y U q →ₗ[ℚ] compactSupportCohomology Y coeff q := by
  let : DecidableEq (CompactSupportIndex Y) := supportIndexDecidableEq _
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  refine Module.DirectLimit.lift ℚ (CompactSupportIndex (TopCat.of U))
    (AmbientOpenStage Y U q) (ambientOpenStageMap Y U q)
    (fun K => compactSupportOf Y coeff q (imageCompactSupport Y U K)) ?_
  intro K L h x
  exact Module.DirectLimit.of_f (hij:=imageCompactSupport_mono Y U h)

theorem ambientOpenToGlobal_of (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) (x : AmbientOpenStage Y U q K) :
    ambientOpenToGlobal Y U q (ambientOpenOf Y U q K x) =
      compactSupportOf Y coeff q (imageCompactSupport Y U K) x := by
  let : DecidableEq (CompactSupportIndex Y) := supportIndexDecidableEq _
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  dsimp only [ambientOpenToGlobal,ambientOpenOf]
  exact Module.DirectLimit.lift_of _ _ x

/-- This is a factorization, not an injectivity claim for extension into global compact support. -/
theorem compactSupportExtension_ambient_factor (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (q : ℕ) :
    (ambientOpenToGlobal Y U q).comp (intrinsicToAmbientOpen Y U hU q) =
      compactSupportExtension Y U hU q := by
  apply LinearMap.ext
  intro z
  obtain ⟨K,x,rfl⟩ := compactSupport_representative (TopCat.of U) coeff q z
  simp only [LinearMap.comp_apply,intrinsicToAmbientOpen_of,ambientOpenToGlobal_of,
    compactSupportExtension_of]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
