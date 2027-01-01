import PD081057LocalCycleRepresentativeV2
import PD081057FourCellLiteralUnionRefinement
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- The closed original γ on the same closed four-cell chain is represented
by the exact local cap in literal U∪V. -/
theorem actual_four_literal_union_cycle_readback (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (hV : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (p q m : ℕ)
    (hm : (ComplexShape.down ℕ).next (p+q) = m)
    (a : (relQ (subsetPair Y (K ∪ L)ᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y (K ∪ L)ᶜ)).d (p+1) p ≫ a = 0)
    (c : (actualFourCellChains Y K L U V).X (p+q))
    (hc : (actualFourCellChains Y K L U V).d (p+q) m c = 0) :
    ∃ w : (awQChains (subsetPair Y (U ∪ V)).left).cycles q,
      actualLocalCapMap Y (K ∪ L) (U ∪ V) p q a ((actualFourToLocalLiteralUnion Y K L U V).f (p+q) c) =
        (awQChains (subsetPair Y (U ∪ V)).left).iCycles q w ∧
      actualLocalAbsoluteGradedCap Y (K ∪ L) (U ∪ V)
        (hK.union hL) (hU.union hV) (Set.union_subset_union hKU hLV) p q a ha
        (HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (p+q)
          ((actualFourCellChains Y K L U V).homologyπ (p+q)
            ((actualFourCellChains Y K L U V).moduleCatCyclesMk c m hm hc))) =
        (awQChains (subsetPair Y (U ∪ V)).left).homologyπ q w := by
  let F := actualFourToLocalLiteralUnion Y K L U V
  have hf : (actualLocalSmallChains Y (K ∪ L) (U ∪ V)).d (p+q) m (F.f (p+q) c) = 0 := by
    have h := ConcreteCategory.congr_hom (F.comm (p+q) m) c
    change (actualLocalSmallChains Y (K ∪ L) (U ∪ V)).d (p+q) m (F.f (p+q) c) =
      F.f m ((actualFourCellChains Y K L U V).d (p+q) m c) at h
    exact h.trans (by rw [hc,map_zero])
  let z := (actualLocalSmallChains Y (K ∪ L) (U ∪ V)).moduleCatCyclesMk (F.f (p+q) c) m hm hf
  obtain ⟨w,hw,he⟩ := actual_local_cycle_representative Y (K ∪ L) (U ∪ V) p q a ha z
  refine ⟨w,?_,?_⟩
  · simpa only [z,HomologicalComplex.iCycles_moduleCatCyclesMk] using hw
  · have hr := ConcreteCategory.congr_hom (actual_four_literal_union_cap Y K L U V hK hL hU hV hKU hLV p q a ha)
      ((actualFourCellChains Y K L U V).homologyπ (p+q)
        ((actualFourCellChains Y K L U V).moduleCatCyclesMk c m hm hc))
    have hh := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk F c m hm hc
    exact hr.trans ((congrArg (fun x => actualLocalGradedCap Y (K ∪ L) (U ∪ V) p a ha q x) hh).trans he)

#print axioms actual_four_literal_union_cycle_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
