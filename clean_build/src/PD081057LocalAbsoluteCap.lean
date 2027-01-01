import PD081057LocalCapHomology
import PD081057OrdinaryTargetComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_support_open_cover (Y : TopCat.{0}) (K U : Set Y) (inside : K ⊆ U) :
    Kᶜ ∪ U = univ := by
  ext y
  simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
  by_cases hy : y ∈ K
  · exact Or.inr (inside hy)
  · exact Or.inl hy

def actualLocalAbsoluteCap22 (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (a : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0) :
    (awQChains Y).homology 4 ⟶ (awQChains (subsetPair Y U).left).homology 2 :=
  (actualOrdinarySmallIso Y Kᶜ U hK.isOpen_compl hU
    (actual_support_open_cover Y K U inside) 4).inv ≫ actualLocalCapHom22 Y K U a ha

theorem actual_local_absolute_small_readback (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (a : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0) :
    HomologicalComplex.homologyMap
      (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff) 4 ≫
        actualLocalAbsoluteCap22 Y K U hK hU inside a ha = actualLocalCapHom22 Y K U a ha := by
  have hs : (actualOrdinarySmallIso Y Kᶜ U hK.isOpen_compl hU
      (actual_support_open_cover Y K U inside) 4).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff) 4 :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  rw [← hs]
  simp only [actualLocalAbsoluteCap22,Iso.hom_inv_id_assoc]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
