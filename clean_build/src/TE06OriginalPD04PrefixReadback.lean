import TE06OriginalTwoSquareWords
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeLiteralProductSimplices

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW

theorem original22_pd04_left (i : Fin 6) (j : Fin 5) :
    (shuffleLeft (original22Word i)).toOrderHom j = PD04.prefix22 i false j := by
  fin_cases i <;> fin_cases j <;> decide

theorem original22_pd04_right (i : Fin 6) (j : Fin 5) :
    (shuffleRight (original22Word i)).toOrderHom j = PD04.prefix22 i true j := by
  fin_cases i <;> fin_cases j <;> decide

theorem original22_pd04_sign (i : Fin 6) :
    shuffleSign (original22Word i) = PD04.shuffleSign22 i := by
  rw [original22_shuffleSign]
  rfl

#print axioms original22_pd04_left
#print axioms original22_pd04_right
#print axioms original22_pd04_sign

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
