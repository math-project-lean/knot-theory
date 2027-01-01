import PD081057FourCellCover
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

abbrev actualFourCellChains (Y : TopCat.{0}) (K L U V : Set Y) :=
  (Y.smallSingularSubcomplex (actualFourCellCover K L U V)).toSSet.chainComplex coeff

def actualFourCellForget (Y : TopCat.{0}) (K L U V : Set Y) :=
  SSet.chainComplexMap (Y.smallSingularSubcomplex (actualFourCellCover K L U V)).ι coeff

theorem actual_four_cell_cycle (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (hV : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (n : ℕ) (v : (awQChains Y).homology (n+1)) :
    ∃ (c : (actualFourCellChains Y K L U V).X (n+1))
      (hc : (actualFourCellChains Y K L U V).d (n+1) n c = 0),
      (HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (n+1)).hom
        ((actualFourCellChains Y K L U V).homologyπ (n+1)
          ((actualFourCellChains Y K L U V).moduleCatCyclesMk c n (by simp) hc)) = v := by
  let e := TauCeti.smallSingularHomologyIso coeff (actualFourCellCover K L U V)
    (actual_four_cell_open Y K L U V hK hL hU hV)
    (actual_four_cell_cover Y K L U V hKU hLV) (n+1)
  obtain ⟨c,hc,hcv⟩ := (actualFourCellChains Y K L U V).exists_homologyπ_moduleCatCyclesMk_eq
    n (by simp) (e.inv.hom v)
  refine ⟨c,hc,?_⟩
  have he : e.hom = HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (n+1) :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  rw [hcv,←he]
  exact ConcreteCategory.congr_hom e.inv_hom_id v
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
