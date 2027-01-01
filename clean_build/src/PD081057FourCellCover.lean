import PD081057LocalSmallRefinement
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

def actualFourCellCover {Y : Type} (K L U V : Set Y) : Fin 4 → Set Y :=
  ![U ∩ V, U ∩ Lᶜ, Kᶜ ∩ V, Kᶜ ∩ Lᶜ]

theorem actual_four_cell_open (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (hV : IsOpen V)
    (i : Fin 4) : IsOpen (actualFourCellCover K L U V i) := by
  fin_cases i
  · exact hU.inter hV
  · exact hU.inter hL.isOpen_compl
  · exact hK.isOpen_compl.inter hV
  · exact hK.isOpen_compl.inter hL.isOpen_compl

theorem actual_four_cell_cover (Y : TopCat.{0}) (K L U V : Set Y)
    (hKU : K ⊆ U) (hLV : L ⊆ V) :
    (⋃ i, actualFourCellCover K L U V i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  by_cases hk : y ∈ K
  · by_cases hl : y ∈ L
    · exact Set.mem_iUnion.mpr ⟨0,hKU hk,hLV hl⟩
    · exact Set.mem_iUnion.mpr ⟨1,hKU hk,hl⟩
  · by_cases hl : y ∈ L
    · exact Set.mem_iUnion.mpr ⟨2,hk,hLV hl⟩
    · exact Set.mem_iUnion.mpr ⟨3,hk,hl⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
