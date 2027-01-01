import PD081057SignedFullIntersectionCycle
import PD081057LocalCycleRepresentativeV2

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- Relabel only the degree of the already fixed ambient homology class. -/
def actualAmbientHomologyDegreeCast (Y : TopCat.{0}) {n m : ℕ} (h : n = m) :
    (awQChains Y).homology n ⟶ (awQChains Y).homology m :=
  eqToHom (congrArg (fun k => (awQChains Y).homology k) h)

private theorem actual_full_intersection_cycle_at_degree
    (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (hV : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (p q n m : ℕ)
    (hn : n = (p+1)+q) (hm : (ComplexShape.down ℕ).next n = m)
    (θ : (relQ (subsetPair Y (K ∩ L)ᶜ)).X (p+1) ⟶ coeff)
    (hθ : (relQ (subsetPair Y (K ∩ L)ᶜ)).d (p+2) (p+1) ≫ θ = 0)
    (c : (actualFourCellChains Y K L U V).X n)
    (hc : (actualFourCellChains Y K L U V).d n m c = 0) :
    ∃ w : (awQChains (subsetPair Y (U ∩ V)).left).cycles q,
      (actualLocalCapMap Y (K ∩ L) (U ∩ V) (p+1) q θ).hom
        (((actualFourToLocalLiteralIntersection Y K L U V).f ((p+1)+q)).hom
          ((complexCast (actualFourCellChains Y K L U V) hn).hom c)) =
        ((awQChains (subsetPair Y (U ∩ V)).left).iCycles q).hom w ∧
      (actualLocalAbsoluteGradedCap Y (K ∩ L) (U ∩ V)
        (hK.inter hL) (hU.inter hV) (Set.inter_subset_inter hKU hLV) (p+1) q θ hθ).hom
        ((actualAmbientHomologyDegreeCast Y hn).hom
          ((HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) n).hom
            (((actualFourCellChains Y K L U V).homologyπ n).hom
              ((actualFourCellChains Y K L U V).moduleCatCyclesMk c m hm hc)))) =
        ((awQChains (subsetPair Y (U ∩ V)).left).homologyπ q).hom w := by
  subst n
  let F := actualFourToLocalLiteralIntersection Y K L U V
  have hf : (actualLocalSmallChains Y (K ∩ L) (U ∩ V)).d ((p+1)+q) m
      (F.f ((p+1)+q) c) = 0 := by
    have h := ConcreteCategory.congr_hom (F.comm ((p+1)+q) m) c
    change (actualLocalSmallChains Y (K ∩ L) (U ∩ V)).d ((p+1)+q) m
      (F.f ((p+1)+q) c) = F.f m ((actualFourCellChains Y K L U V).d ((p+1)+q) m c) at h
    exact h.trans (by rw [hc,map_zero])
  let z := (actualLocalSmallChains Y (K ∩ L) (U ∩ V)).moduleCatCyclesMk
    (F.f ((p+1)+q) c) m hm hf
  obtain ⟨w,hw,he⟩ := actual_local_cycle_representative Y (K ∩ L) (U ∩ V) (p+1) q θ hθ z
  refine ⟨w,?_,?_⟩
  · simpa [complexCast,z,HomologicalComplex.iCycles_moduleCatCyclesMk] using hw
  · have hr := ConcreteCategory.congr_hom
      (actual_four_literal_intersection_cap Y K L U V hK hL hU hV hKU hLV (p+1) q θ hθ)
      ((actualFourCellChains Y K L U V).homologyπ ((p+1)+q)
        ((actualFourCellChains Y K L U V).moduleCatCyclesMk c m hm hc))
    have hh := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk F c m hm hc
    have hwr := hr.trans
      ((congrArg (fun x => actualLocalGradedCap Y (K ∩ L) (U ∩ V) (p+1) θ hθ q x) hh).trans he)
    simpa [actualAmbientHomologyDegreeCast] using hwr

/-- Finite exact RHS bridge. No new cochain or chain is chosen in the ambient
space: the inverse selects θ using the same z₁, and the same original c
represents v in both parenthesizations of its degree. -/
theorem actual_signed_full_intersection_graded
    (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (hV : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (p q : ℕ)
    (z₁ : (dualSupportRow K L).X₁.cycles (p+1))
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : ((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c = 0)
    (vY : (awQChains Y).homology (p+q+1))
    (hcv : (HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (p+q+1)).hom
      (((actualFourCellChains Y K L U V).homologyπ (p+q+1)).hom
        ((actualFourCellChains Y K L U V).moduleCatCyclesMk c (p+q) (by simp) hc)) = vY)
    (bC : (awQChains (subsetPair Y (U ∩ V)).left).cycles q)
    (hbC : ((awQChains (subsetPair Y (U ∩ V)).left).iCycles q).hom bC =
      ((-1 : ℤ)^(p+1)) • (actualFourSumCapMap Y K L U V (p+1) q
        (actualSumRowCochain Y K L (p+1) ((dualSupportRow K L).X₁.iCycles (p+1) z₁))).hom
          ((complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q)).hom c)) :
    ((awQChains (subsetPair Y (U ∩ V)).left).homologyπ q).hom bC =
      ((-1 : ℤ)^(p+1)) •
        (actualLocalGradedSupportClass Y (K ∩ L) (U ∩ V)
          (hK.inter hL) (hU.inter hV) (Set.inter_subset_inter hKU hLV) (p+1) q
          ((supportIntersectionComparisonIso K L hK hL (p+1)).inv
            ((dualSupportRow K L).X₁.homologyπ (p+1) z₁))).hom
          ((actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom vY) := by
  obtain ⟨θ,hθ,hclass,w,hw,hπ⟩ :=
    actual_signed_full_intersection_cycle Y K L U V hK hL p q z₁ c hc bC hbC
  have hθ' : (relQ (subsetPair Y (K ∩ L)ᶜ)).d (p+2) (p+1) ≫ θ = 0 := hθ
  let s : ℤ := (-1)^(p+1)
  let J := awQChains (subsetPair Y (U ∩ V)).left
  let hn : p+q+1=(p+1)+q := by omega
  let t : J.X q := (actualLocalCapMap Y (K ∩ L) (U ∩ V) (p+1) q θ).hom
    (((actualFourToLocalLiteralIntersection Y K L U V).f ((p+1)+q)).hom
      ((complexCast (actualFourCellChains Y K L U V) hn).hom c))
  obtain ⟨u,hu,hAbs⟩ := actual_full_intersection_cycle_at_degree Y K L U V
    hK hL hU hV hKU hLV p q (p+q+1) (p+q) hn (by simp) θ hθ' c hc
  rw [hcv] at hAbs
  change t = (J.iCycles q).hom u at hu
  change (J.iCycles q).hom w = s • t at hw
  have hi : Function.Injective (J.iCycles q).hom :=
    (ModuleCat.mono_iff_injective (J.iCycles q)).mp inferInstance
  have hwu : w = s • u := hi (hw.trans ((congrArg (fun x : J.X q => s • x) hu).trans
    (map_zsmul (J.iCycles q).hom s u).symm))
  have hclass' : actualCoclass Y (K ∩ L)ᶜ (p+1) θ hθ' =
      (supportIntersectionComparisonIso K L hK hL (p+1)).inv
        ((dualSupportRow K L).X₁.homologyπ (p+1) z₁) := hclass
  rw [← hclass', actual_local_graded_class_representative]
  change (J.homologyπ q).hom bC = s • _
  calc
    (J.homologyπ q).hom bC = (J.homologyπ q).hom w := hπ
    _ = (J.homologyπ q).hom (s • u) := congrArg (J.homologyπ q).hom hwu
    _ = s • (J.homologyπ q).hom u := map_zsmul (J.homologyπ q).hom s u
    _ = _ := congrArg (fun x : J.homology q => s • x) hAbs.symm

#print axioms actual_signed_full_intersection_graded

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
