import PD081057SupportCapCompatibilityV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

def actualCompactCapStageAdd (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) (K : CompactSupportIndex Y) :
    SupportStage Y coeff 2 K →+ (awQChains Y).homology 2 where
  toFun c := capH24 (PD05.supportPair K.val) c (PD06.absoluteRestriction Y 4 K.val v)
  map_zero' := by
    let hA := K.property.isClosed.isOpen_compl
    rw [← actualAbsoluteClassCap_eq_capH24 Y K.valᶜ hA]
    change (originalAbsoluteOutputIso Y 2).hom
      (actualClassCap Y K.valᶜ ∅ hA isOpen_empty 2 2 0
        ((originalUnionEmptyIso Y K.valᶜ 4).inv (PD06.absoluteRestriction Y 4 K.val v))) = 0
    change (originalAbsoluteOutputIso Y 2).hom
      (actualClassCapLinear Y K.valᶜ ∅ hA isOpen_empty 2 2 0
        ((originalUnionEmptyIso Y K.valᶜ 4).inv (PD06.absoluteRestriction Y 4 K.val v))) = 0
    rw [map_zero]
    exact map_zero _
  map_add' c d := by
    let hA := K.property.isClosed.isOpen_compl
    rw [← actualAbsoluteClassCap_eq_capH24 Y K.valᶜ hA,
      ← actualAbsoluteClassCap_eq_capH24 Y K.valᶜ hA,
      ← actualAbsoluteClassCap_eq_capH24 Y K.valᶜ hA]
    change (originalAbsoluteOutputIso Y 2).hom
      (actualClassCap Y K.valᶜ ∅ hA isOpen_empty 2 2 (c+d)
        ((originalUnionEmptyIso Y K.valᶜ 4).inv (PD06.absoluteRestriction Y 4 K.val v))) = _
    rw [actualClassCap_add]
    exact map_add _ _ _

def actualCompactCapStage (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) (K : CompactSupportIndex Y) :
    SupportStage Y coeff 2 K →ₗ[ℚ] (awQChains Y).homology 2 :=
  (actualCompactCapStageAdd Y v K).toRatLinearMap

theorem actualCompactCapStage_compatible (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) (K L : CompactSupportIndex Y) (h : K ≤ L)
    (c : SupportStage Y coeff 2 K) :
    actualCompactCapStage Y v L (supportStageMap Y coeff 2 K L h c) = actualCompactCapStage Y v K c :=
  (original_cap_support_compatibility Y h v c).symm

/-- Actual Hc^2 with its original directed compact supports, applied to the SAME
absolute H4 class. No claim that an arbitrary space has a fundamental class. -/
def actualCompactCap (Y : TopCat.{0}) [T2Space Y] (v : (awQChains Y).homology 4) :
    compactSupportCohomology Y coeff 2 →ₗ[ℚ] (awQChains Y).homology 2 :=
  Module.DirectLimit.lift ℚ (CompactSupportIndex Y) (SupportStage Y coeff 2) (supportStageMap Y coeff 2)
    (actualCompactCapStage Y v) (actualCompactCapStage_compatible Y v)

theorem actualCompactCap_representative (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) (K : CompactSupportIndex Y) (c : SupportStage Y coeff 2 K) :
    actualCompactCap Y v (compactSupportOf Y coeff 2 K c) =
      capH24 (PD05.supportPair K.val) c (PD06.absoluteRestriction Y 4 K.val v) :=
  Module.DirectLimit.lift_of _ _ c
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
