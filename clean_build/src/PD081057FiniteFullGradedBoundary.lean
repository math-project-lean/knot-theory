import PD081057SignedFullIntersectionGraded
import PD081057FiniteSameWitnessUnionRepV3

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- The actual unaugmented finite-support compatibility: use the one original
support boundary lift and the one original four-cell cycle, assemble the same
ordinary connecting class, then identify the full intersection cohomology
class by its exact comparison inverse. -/
theorem actual_finite_full_graded_boundary
    (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (hV : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (p q : ℕ)
    (x : supportCohomology Y coeff (K ∪ L) p)
    (vY : (awQChains Y).homology (p+q+1)) :
    (actualOpenOrdinaryBoundary Y U V hU hV q).hom
      ((actualLocalGradedSupportClass Y (K ∪ L) (U ∪ V)
        (hK.union hL) (hU.union hV) (Set.union_subset_union hKU hLV) p (q+1) x).hom vY) =
      ((-1 : ℤ)^(p+1)) •
        (actualLocalGradedSupportClass Y (K ∩ L) (U ∩ V)
          (hK.inter hL) (hU.inter hV) (Set.inter_subset_inter hKU hLV) (p+1) q
          ((supportCohomologyBoundary K L hK hL p x))).hom
          ((actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom vY) := by
  obtain ⟨z₃,a,z₁,hx,_hg,_hf,hδ,hΓ,hKleg,hLleg⟩ :=
    actual_support_delta_lifts_with_ambient_slots Y K L hK hL p x
  obtain ⟨c,hc,hcv⟩ := actual_four_cell_cycle Y K L U V hK hL hU hV hKU hLV (p+q) vY
  let R := relativeCochains Y (K ∪ L)ᶜ
  let g : R.cycles p := z₃
  let γ : (relQ (subsetPair Y (K ∪ L)ᶜ)).X p ⟶ coeff := (R.iCycles p).hom g
  let β := ((dualSupportRow K L).X₁.iCycles (p+1)).hom z₁
  have hzd : R.iCycles p ≫ R.d p (p+1) = 0 := by
    simp only [HomologicalComplex.iCycles_d]
  have hγ0 := ConcreteCategory.congr_hom hzd g
  change (R.d p (p+1)).hom γ = 0 at hγ0
  have hγ : (relQ (subsetPair Y (K ∪ L)ᶜ)).d (p+1) p ≫ γ = 0 := hγ0
  have hmk : R.moduleCatCyclesMk γ (p+1) (by simp) hγ = g := by
    apply (ModuleCat.mono_iff_injective (R.iCycles p)).mp inferInstance
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
    rfl
  have hx' : actualCoclass Y (K ∪ L)ᶜ p γ hγ = x := by
    change (R.homologyπ p).hom (R.moduleCatCyclesMk γ (p+1) (by simp) hγ) = x
    rw [hmk]
    exact hx
  obtain ⟨bC,hbC,hOpen⟩ := actual_finite_same_witness_union_delta Y K L U V
    hK hL hU hV hKU hLV p q a β hKleg hLleg γ hγ hΓ c hc vY hcv
  have hβ := actual_signed_full_intersection_graded Y K L U V
    hK hL hU hV hKU hLV p q z₁ c hc vY hcv bC hbC
  rw [hδ, ← hx', actual_local_graded_class_representative]
  exact hOpen.trans hβ

#print axioms actual_finite_full_graded_boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
