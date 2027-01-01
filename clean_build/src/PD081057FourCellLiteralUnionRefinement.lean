import PD081057FourCellLocalCap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory TopCat

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

def actualFourLiteralUnionIndex : Fin 4 → Fin 2 := ![1,1,1,0]

theorem actual_four_literal_union_maps
    (Y : TopCat.{0}) (K L U V : Set Y) (i : Fin 4) :
    MapsTo (𝟙 Y) (actualFourCellCover K L U V i)
      (![(K ∪ L)ᶜ,U ∪ V] (actualFourLiteralUnionIndex i)) := by
  fin_cases i
  · exact fun _ hz => Or.inl hz.1
  · exact fun _ hz => Or.inl hz.1
  · exact fun _ hz => Or.inr hz.2
  · exact fun _ hz hz' => hz'.elim hz.1 hz.2

def actualFourToLocalLiteralUnion (Y : TopCat.{0}) (K L U V : Set Y) :
    actualFourCellChains Y K L U V ⟶ actualLocalSmallChains Y (K ∪ L) (U ∪ V) :=
  SSet.chainComplexMap
    (smallSingularSubcomplexMap (actualFourCellCover K L U V) ![(K ∪ L)ᶜ,U ∪ V]
      (𝟙 Y) actualFourLiteralUnionIndex (actual_four_literal_union_maps Y K L U V)) coeff

theorem actual_four_literal_union_forget (Y : TopCat.{0}) (K L U V : Set Y) :
    actualFourToLocalLiteralUnion Y K L U V ≫
      SSet.chainComplexMap (unionSmallDenominator Y (K ∪ L)ᶜ (U ∪ V)).ι coeff =
      actualFourCellForget Y K L U V :=
  actual_small_refinement_forget Y _ _ _ (actual_four_literal_union_maps Y K L U V)

/-- The exact original union local cap of the closed class γ on the same
four-cell input, via the literal [1,1,1,0] refinement. -/
theorem actual_four_literal_union_cap
    (Y : TopCat.{0}) (K L U V : Set Y) (hK : IsClosed K) (hL : IsClosed L)
    (hU : IsOpen U) (hV : IsOpen V) (hKU : K ⊆ U) (hLV : L ⊆ V) (p q : ℕ)
    (γ : (relQ (subsetPair Y (K ∪ L)ᶜ)).X p ⟶ coeff)
    (hγ : (relQ (subsetPair Y (K ∪ L)ᶜ)).d (p+1) p ≫ γ = 0) :
    HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (p+q) ≫
      actualLocalAbsoluteGradedCap Y (K ∪ L) (U ∪ V)
        (hK.union hL) (hU.union hV) (Set.union_subset_union hKU hLV) p q γ hγ =
    HomologicalComplex.homologyMap (actualFourToLocalLiteralUnion Y K L U V) (p+q) ≫
      actualLocalGradedCap Y (K ∪ L) (U ∪ V) p γ hγ q := by
  rw [←actual_four_literal_union_forget,HomologicalComplex.homologyMap_comp,
    Category.assoc,actual_local_absolute_graded_small]

#print axioms actual_four_literal_union_maps
#print axioms actual_four_literal_union_forget
#print axioms actual_four_literal_union_cap

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
