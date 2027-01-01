import PD081057FourCellLocalMaps
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_small_refinement_forget {ι κ : Type} (Y : TopCat.{0})
    (S : ι → Set Y) (T : κ → Set Y) (r : ι → κ)
    (h : ∀ i, MapsTo (𝟙 Y) (S i) (T (r i))) :
    SSet.chainComplexMap (smallSingularSubcomplexMap S T (𝟙 Y) r h) coeff ≫
      SSet.chainComplexMap (Y.smallSingularSubcomplex T).ι coeff =
      SSet.chainComplexMap (Y.smallSingularSubcomplex S).ι coeff := by
  have he := smallSingularSubcomplexMap_ι S T (𝟙 Y) r h
  rw [TopCat.toSSet.map_id,Category.comp_id] at he
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map _ = _
  rw [←Functor.map_comp,he]

theorem actual_four_left_forget (Y : TopCat.{0}) (K L U V : Set Y) :
    actualFourToLocalLeft Y K L U V ≫
      SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff =
      actualFourCellForget Y K L U V :=
  actual_small_refinement_forget Y _ _ _ (actual_four_left_maps Y K L U V)

theorem actual_four_right_forget (Y : TopCat.{0}) (K L U V : Set Y) :
    actualFourToLocalRight Y K L U V ≫
      SSet.chainComplexMap (unionSmallDenominator Y Lᶜ V).ι coeff =
      actualFourCellForget Y K L U V :=
  actual_small_refinement_forget Y _ _ _ (actual_four_right_maps Y K L U V)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
