import PD081057CompactCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actualCompactCap_signed_hull (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) (K : CompactSupportIndex Y)
    {F : Set Y} {o : ∀ p : Y, PD05.supportH 4 ({p}:Set Y)}
    (H : PD06.SignedHullAt 4 F o K.val)
    (pos : PD05.positiveReadback 4 o (PD06.absoluteRestriction Y 4 F v))
    (c : SupportStage Y coeff 2 K) :
    actualCompactCap Y v (compactSupportOf Y coeff 2 K c) =
      capH24 (PD05.supportPair K.val) c H.restrict := by
  rw [actualCompactCap_representative]
  have hh := H.restrict_eq_full (PD06.absoluteRestriction Y 4 F v) pos
  have hc := ConcreteCategory.congr_hom
    (original_absoluteRestriction_comp Y (H.covers.trans H.small)) v
  change PD05.supportRestriction 4 (H.covers.trans H.small)
    (PD06.absoluteRestriction Y 4 F v) = PD06.absoluteRestriction Y 4 K.val v at hc
  exact congrArg (capH24 (PD05.supportPair K.val) c) (hh.trans hc).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
