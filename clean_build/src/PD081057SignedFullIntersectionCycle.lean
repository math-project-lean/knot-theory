import PD081057LiteralIntersectionInverseChain

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- The exact inverse-selected full-intersection cochain gives the same signed
local homology class on the same original four-cell input as the raw signed
sum-relative cap. Only the actual local boundary supplied by the original
correction is used. -/
theorem actual_signed_full_intersection_cycle
    (Y : TopCat.{0}) (K L U V : Set Y) (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ)
    (z₁ : (dualSupportRow K L).X₁.cycles (p+1))
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : ((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c = 0)
    (bC : (awQChains (subsetPair Y (U ∩ V)).left).cycles q)
    (hbC : ((awQChains (subsetPair Y (U ∩ V)).left).iCycles q).hom bC =
      ((-1 : ℤ)^(p+1)) • (actualFourSumCapMap Y K L U V (p+1) q
        (actualSumRowCochain Y K L (p+1) ((dualSupportRow K L).X₁.iCycles (p+1) z₁))).hom
          ((complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q)).hom c)) :
    ∃ (θ : (relativeCochains Y (K ∩ L)ᶜ).X (p+1))
      (hθ : (relativeCochains Y (K ∩ L)ᶜ).d (p+1) (p+2) θ = 0),
      (relativeCochains Y (K ∩ L)ᶜ).homologyπ (p+1)
        ((relativeCochains Y (K ∩ L)ᶜ).moduleCatCyclesMk θ (p+2) (by simp) hθ) =
          (supportIntersectionComparisonIso K L hK hL (p+1)).inv
            ((dualSupportRow K L).X₁.homologyπ (p+1) z₁) ∧
      ∃ w : (awQChains (subsetPair Y (U ∩ V)).left).cycles q,
        ((awQChains (subsetPair Y (U ∩ V)).left).iCycles q).hom w =
          ((-1 : ℤ)^(p+1)) • (actualLocalCapMap Y (K ∩ L) (U ∩ V) (p+1) q θ).hom
            (((actualFourToLocalLiteralIntersection Y K L U V).f ((p+1)+q)).hom
              ((complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q)).hom c)) ∧
        ((awQChains (subsetPair Y (U ∩ V)).left).homologyπ q).hom bC =
          ((awQChains (subsetPair Y (U ∩ V)).left).homologyπ q).hom w := by
  obtain ⟨θ,hθ,hclass,hcorrection⟩ := actual_inverse_cap_correction Y K L U V hK hL p z₁
  obtain ⟨e,he⟩ := hcorrection q c hc
  let J := awQChains (subsetPair Y (U ∩ V)).left
  let r := (ComplexShape.down ℕ).next q
  let s : ℤ := (-1)^(p+1)
  let c' := (complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q)).hom c
  let β := actualSumRowCochain Y K L (p+1) ((dualSupportRow K L).X₁.iCycles (p+1) z₁)
  let F := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map (PD05.ambientSmallToFull K L).op
  let θs := actualSumRowCochain Y K L (p+1) (F.f (p+1) θ)
  let t : J.X q := (actualFourSumCapMap Y K L U V (p+1) q β).hom c'
  let t' : J.X q := (actualFourSumCapMap Y K L U V (p+1) q θs).hom c'
  let ℓ : J.X q := (actualLocalCapMap Y (K ∩ L) (U ∩ V) (p+1) q θ).hom
    (((actualFourToLocalLiteralIntersection Y K L U V).f ((p+1)+q)).hom c')
  have ht' : t' = ℓ := actual_literal_intersection_restricted_cap_chain Y K L U V (p+1) q θ c'
  change (J.d (q+1) q).hom e = t - t' at he
  have he' : (J.d (q+1) q).hom e = t - ℓ := he.trans (congrArg (fun x => t - x) ht')
  change (J.iCycles q).hom bC = s • t at hbC
  have hD : (J.d (q+1) q).hom (s • e) =
      (J.iCycles q).hom bC - s • ℓ := by
    rw [map_zsmul, he', smul_sub, hbC]
  have hbEq : J.iCycles q ≫ J.d q r = 0 := by simp only [HomologicalComplex.iCycles_d]
  have hb := ConcreteCategory.congr_hom hbEq bC
  change (J.d q r).hom ((J.iCycles q).hom bC) = 0 at hb
  have hdd : J.d (q+1) q ≫ J.d q r = 0 := by simp only [HomologicalComplex.d_comp_d]
  have hx := ConcreteCategory.congr_hom hdd (s • e)
  change (J.d q r).hom ((J.d (q+1) q).hom (s • e)) = 0 at hx
  rw [hD, map_sub, hb, zero_sub] at hx
  have hclosed : (J.d q r).hom (s • ℓ) = 0 := neg_eq_zero.mp hx
  let w := J.moduleCatCyclesMk (s • ℓ) r rfl hclosed
  have hw : (J.iCycles q).hom w = s • ℓ := by
    simp only [w,HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine ⟨θ,hθ,hclass,w,hw,?_⟩
  apply (J.moduleCat_homologyπ_eq_iff (n:=q) (m:=q+1) (by simp) bC w).mpr
  exact ⟨s • e, hD.trans (congrArg (fun x => (J.iCycles q).hom bC - x) hw.symm)⟩

#print axioms actual_signed_full_intersection_cycle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
