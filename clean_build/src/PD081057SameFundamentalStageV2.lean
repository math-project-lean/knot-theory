import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD08CofinalStageCapCalculation
import PD081057PublicOriginalCapV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actualAbsoluteClassCap_eq_capH24 (Y : TopCat.{0}) (A : Set Y) (hA : IsOpen A)
    (c : (relativeCochains Y A).homology 2) (Z : (relativeChains Y A).homology 4) :
    actualAbsoluteClassCap Y A hA 2 2 c Z = capH24 (subsetPair Y A) c Z := by
  obtain ⟨a,ha,hc⟩ := actualCoclass_representatives Y A 2 c
  rw [← hc,actualAbsoluteClassCap_eq_original]
  exact originalRelativeCapHom_eq_capH24 (subsetPair Y A) a ha Z

/-- The current actual public cap, evaluated on the genuine finite signed hull,
uses the restriction of the SAME original positive fundamental class. -/
theorem actual_public_cap_same_fundamental {X : Type} [TopologicalSpace X]
    {F K : Set X} {o : ∀ p : X, PD05.supportH 4 ({p}:Set X)}
    (hK : IsClosed K) (H : PD06.SignedHullAt 4 F o K)
    (z : PD05.supportH 4 F) (pos : PD05.positiveReadback 4 o z)
    (c : (dualQ (PD05.supportPair K)).homology 2) :
    actualAbsoluteClassCap (TopCat.of X) Kᶜ hK.isOpen_compl 2 2 c H.restrict =
      capH24 (PD05.supportPair K) c
        (PD05.supportRestriction 4 (H.covers.trans H.small) z) := by
  rw [actualAbsoluteClassCap_eq_capH24]
  exact PD06.cap_actual_finite_stage H z pos c
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
