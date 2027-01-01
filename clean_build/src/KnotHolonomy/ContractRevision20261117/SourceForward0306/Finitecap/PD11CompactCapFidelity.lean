import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11LocalCapFidelity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057

/-- Compact-support representatives retain the literal ambient AW readback. -/
theorem compact_cap_support_representative (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (v : (awQChains Y).homology 4)
    (K : CompactSupportIndex (TopCat.of U)) (a : SupportStage (TopCat.of U) coeff 2 K) :
    (HomologicalComplex.homologyMap (qPush (subsetPair Y U).hom) 2).hom
      (actualLocalGradedCompactCap Y U hU 2 2 v (compactSupportOf _ coeff 2 K a)) =
      Absolute.capH24 Y ((supportForget Y (imageCompactSupport Y U K).val 2).hom
        ((intrinsicCompactExtension Y U hU K 2).hom a)) v := by
  rw [actual_local_graded_compact_representative,local_graded_support_absolute]

/-- Descend the genuine support-stage readback to the accepted direct
limit.  The input equality concerns only the cohomology extension maps. -/
theorem compact_cap_absolute_from_stages (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (v : (awQChains Y).homology 4)
    (f : compactSupportCohomology (TopCat.of U) coeff 2 →ₗ[ℚ] (Absolute.dualQ Y).homology 2)
    (hf : ∀ (K : CompactSupportIndex (TopCat.of U)) (a : SupportStage (TopCat.of U) coeff 2 K),
      f (compactSupportOf _ coeff 2 K a) =
        (supportForget Y (imageCompactSupport Y U K).val 2).hom
          ((intrinsicCompactExtension Y U hU K 2).hom a))
    (z : compactSupportCohomology (TopCat.of U) coeff 2) :
    (HomologicalComplex.homologyMap (qPush (subsetPair Y U).hom) 2).hom
      (actualLocalGradedCompactCap Y U hU 2 2 v z) = Absolute.capH24 Y (f z) v := by
  obtain ⟨K,a,rfl⟩ := PD07Data.actual.representative _ coeff 2 z
  rw [hf,compact_cap_support_representative]

#print axioms compact_cap_support_representative
#print axioms compact_cap_absolute_from_stages
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
