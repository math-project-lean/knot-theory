import KnotHolonomy.ProofExecution20261018.Task0302ActualZeroZeroNumericValue
import KnotHolonomy.ProofExecution20261018.Task0302ActualElevenNumericValue
import KnotHolonomy.ProofExecution20261018.Task0302NorthAvoidance
import KnotHolonomy.ProofExecution20261018.Task0302ActualTenNumericValue

/-!
# The original four-entry actual integral Gauss contract

The original 00 and 11 numerical producers are combined with the previously
accepted original 01 and 10 results. The target is the unchanged original
ActualGaussFourGoal, including its m, positivity, and 2 <= m quantifiers.
-/

set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue

/-- The literal original actual integral Gauss four-entry contract. -/
theorem actualGaussFour_goal :
    KnotHolonomy.ProofContracts20261013.Classical.ActualGaussFourGoal := by
  intro m hm hm2
  exact ⟨ActualZeroZeroNumericValue.actualGauss00_goal m hm,
    NorthAvoidance.actualGaussMatrixZ_zero_one_eq_zero m hm hm2,
    ActualTenNumericValue.actualGauss10_goal m hm hm2,
    ActualElevenNumericValue.actualGauss11_goal m hm⟩

end KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue
