import PD081057LocalSupportClass
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

def actualLocalSmallRefinement (Y : TopCat.{0}) {K L U : Set Y} (h : K ⊆ L) :
    actualLocalSmallChains Y L U ⟶ actualLocalSmallChains Y K U :=
  SSet.chainComplexMap (unionSmallMap (𝟙 Y)
    (show MapsTo (𝟙 Y) Lᶜ Kᶜ from fun _ hz hk => hz (h hk))
    (show MapsTo (𝟙 Y) U U from fun _ hz => hz)).left coeff

theorem actual_local_small_refinement_forget (Y : TopCat.{0}) {K L U : Set Y}
    (h : K ⊆ L) :
    actualLocalSmallRefinement Y (U:=U) h ≫
      SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff =
    SSet.chainComplexMap (unionSmallDenominator Y Lᶜ U).ι coeff := by
  let f := unionSmallMap (𝟙 Y)
    (show MapsTo (𝟙 Y) Lᶜ Kᶜ from fun _ hz hk => hz (h hk))
    (show MapsTo (𝟙 Y) U U from fun _ hz => hz)
  have he : f.left ≫ (unionSmallDenominator Y Kᶜ U).ι =
      (unionSmallDenominator Y Lᶜ U).ι := by
    have hh := f.w
    change f.left ≫ (unionSmallDenominator Y Kᶜ U).ι =
      (unionSmallDenominator Y Lᶜ U).ι ≫ TopCat.toSSet.map (𝟙 Y) at hh
    simpa only [TopCat.toSSet.map_id,Category.comp_id] using hh
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map f.left ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map _ = _
  rw [← Functor.map_comp,he]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
