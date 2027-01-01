import PD071056AmbientIndexEquivV2
import PD071056ExtensionReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

/-- The ambient restricted-support diagram indexed via the proved image/preimage order isomorphism. -/
abbrev AmbientOpenStage (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) : Type :=
  supportCohomology Y coeff (imageCompactSupport Y U K).val q

def ambientOpenStageMap (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K L : CompactSupportIndex (TopCat.of U)) (h : K ≤ L) :
    AmbientOpenStage Y U q K →ₗ[ℚ] AmbientOpenStage Y U q L :=
  (supportCohomologyMap coeff q (imageCompactSupport_mono Y U h)).hom

instance ambientOpenDirectedSystem (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :
    DirectedSystem (AmbientOpenStage Y U q) (fun {_ _} h => ambientOpenStageMap Y U q _ _ h) where
  map_self := by
    intro K x
    exact congrArg (fun f : supportCohomology Y coeff (imageCompactSupport Y U K).val q ⟶
      supportCohomology Y coeff (imageCompactSupport Y U K).val q => f.hom x)
      (supportCohomologyMap_id Y coeff q (imageCompactSupport Y U K).val)
  map_map := by
    intro N L K h j x
    exact congrArg (fun f : supportCohomology Y coeff (imageCompactSupport Y U K).val q ⟶
      supportCohomology Y coeff (imageCompactSupport Y U N).val q => f.hom x)
      (supportCohomologyMap_comp coeff q (imageCompactSupport_mono Y U h)
        (imageCompactSupport_mono Y U j))

abbrev ambientOpenCohomology (Y : TopCat.{0}) (U : Set Y) (q : ℕ) : Type := by
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  exact Module.DirectLimit (AmbientOpenStage Y U q) (ambientOpenStageMap Y U q)

abbrev ambientOpenOf (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) :
    AmbientOpenStage Y U q K →ₗ[ℚ] ambientOpenCohomology Y U q := by
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq _
  exact Module.DirectLimit.of ℚ (CompactSupportIndex (TopCat.of U))
    (AmbientOpenStage Y U q) (ambientOpenStageMap Y U q) K
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
