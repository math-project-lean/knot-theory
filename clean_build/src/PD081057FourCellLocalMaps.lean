import PD081057FourCellCycle
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

def actualFourLeftIndex : Fin 4 → Fin 2 := ![1,1,0,0]
def actualFourRightIndex : Fin 4 → Fin 2 := ![1,0,1,0]

theorem actual_four_left_maps (Y : TopCat.{0}) (K L U V : Set Y) (i : Fin 4) :
    MapsTo (𝟙 Y) (actualFourCellCover K L U V i) (![Kᶜ,U] (actualFourLeftIndex i)) := by
  fin_cases i
  · exact fun _ hz => hz.1
  · exact fun _ hz => hz.1
  · exact fun _ hz => hz.1
  · exact fun _ hz => hz.1

theorem actual_four_right_maps (Y : TopCat.{0}) (K L U V : Set Y) (i : Fin 4) :
    MapsTo (𝟙 Y) (actualFourCellCover K L U V i) (![Lᶜ,V] (actualFourRightIndex i)) := by
  fin_cases i
  · exact fun _ hz => hz.2
  · exact fun _ hz => hz.2
  · exact fun _ hz => hz.2
  · exact fun _ hz => hz.2

def actualFourToLocalLeft (Y : TopCat.{0}) (K L U V : Set Y) :
    actualFourCellChains Y K L U V ⟶ actualLocalSmallChains Y K U :=
  SSet.chainComplexMap (smallSingularSubcomplexMap (actualFourCellCover K L U V) ![Kᶜ,U]
    (𝟙 Y) actualFourLeftIndex (actual_four_left_maps Y K L U V)) coeff

def actualFourToLocalRight (Y : TopCat.{0}) (K L U V : Set Y) :
    actualFourCellChains Y K L U V ⟶ actualLocalSmallChains Y L V :=
  SSet.chainComplexMap (smallSingularSubcomplexMap (actualFourCellCover K L U V) ![Lᶜ,V]
    (𝟙 Y) actualFourRightIndex (actual_four_right_maps Y K L U V)) coeff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
