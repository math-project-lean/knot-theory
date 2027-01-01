import PD071056SignedCohomologyRowV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem signedSupport_union_kernel_witness {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (cK : IsClosed K) (cL : IsClosed L) (q : ℕ)
    (z : supportCohomology (TopCat.of Y) coeff (K ∪ L) q)
    (hz : (supportCohomologyBoundary K L cK cL q).hom z = 0) :
    ∃ w : ↑(supportCohomology (TopCat.of Y) coeff K q ⊞ supportCohomology (TopCat.of Y) coeff L q),
      (supportCohomologyDifference K L q).hom w = z := by
  let I := supportIntersectionComparisonIso K L cK cL (q+1)
  let M := dualSupportMiddleIso K L q
  have hi : Function.Injective I.inv.hom := (ModuleCat.mono_iff_injective I.inv).mp inferInstance
  have hδ : ((dualSupportRow_shortExact K L).δ q (q+1) rfl).hom z = 0 := by
    apply hi
    change I.inv.hom (((dualSupportRow_shortExact K L).δ q (q+1) rfl).hom z) = I.inv.hom 0
    rw [map_zero]
    exact hz
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((dualSupportRow_shortExact K L).homology_exact₃ q (q+1) rfl) z hδ
  have em : M.hom ≫ supportCohomologyDifference K L q =
      HomologicalComplex.homologyMap (dualSupportRow K L).g q := by
    unfold M supportCohomologyDifference
    rw [← dualSupportMiddle_second,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  refine ⟨M.hom.hom w,?_⟩
  exact (congrArg (fun f => f.hom w) em).trans hw

theorem signedSupport_intersection_kernel_witness {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (cK : IsClosed K) (cL : IsClosed L) (q : ℕ)
    (z : supportCohomology (TopCat.of Y) coeff (K ∩ L) (q+1))
    (hz : (supportCohomologyDiagonal K L (q+1)).hom z = 0) :
    ∃ w : supportCohomology (TopCat.of Y) coeff (K ∪ L) q,
      (supportCohomologyBoundary K L cK cL q).hom w = z := by
  let I := supportIntersectionComparisonIso K L cK cL (q+1)
  let M := dualSupportMiddleIso K L (q+1)
  have hm : Function.Injective M.hom.hom := (ModuleCat.mono_iff_injective M.hom).mp inferInstance
  have hf : (HomologicalComplex.homologyMap (dualSupportRow K L).f (q+1)).hom (I.hom.hom z) = 0 := by
    apply hm
    rw [map_zero]
    have e := congrArg (fun f => f.hom z) (dualSupportMiddle_first K L (q+1))
    exact e.trans hz
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((dualSupportRow_shortExact K L).homology_exact₁ q (q+1) rfl) (I.hom.hom z) hf
  refine ⟨w,?_⟩
  change I.inv.hom (((dualSupportRow_shortExact K L).δ q (q+1) rfl).hom w) = z
  rw [hw]
  exact congrArg (fun f => f.hom z) I.hom_inv_id
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
