import KnotHolonomy.ProofPlan.W03_06.FullOriginalContract
import KnotHolonomy.ProofPlan.W03_06.FullRealLTSurface

/-!
The full-real LT supplier for the original task03.06 contract.  It uses the
03.02 actual Gauss four-entry input in the unchanged Fin.rev physical basis.
It proves the inertia of the original actualSurfaceLTMatrix, then uses the
existing definitional actual-target adapter.  No 4D index/bulk supplier is
asserted by this module.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace KnotHolonomy.FullContracts20261013.ClassicalRealization
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofContracts20261013.Classical

/-- Every real frequency strictly above birth through the included literal
upper endpoint has actual Hermitian signature -2. -/
theorem fullIntervalSurfaceLTSignature_of_actualGaussFour
    (hGauss : ActualGaussFourGoal) : FullIntervalSurfaceLTSignatureGoal :=
  actualSurfaceLTSignature_eq_neg_two_full_real hGauss

/-- Surface and identical actual-target LT output on the full real interval. -/
theorem fullIntervalLTOutput_of_actualGaussFour
    (hGauss : ActualGaussFourGoal) : FullIntervalLTOutput := by
  have hsurface := fullIntervalSurfaceLTSignature_of_actualGaussFour hGauss
  exact ⟨hsurface, fullIntervalTarget_of_surface hsurface⟩

end KnotHolonomy.FullContracts20261013.ClassicalRealization

namespace KnotHolonomy.FullContracts20261013.EndpointIndexContracts.Task0306
universe u

/-- The LT half follows from the literal original input.  The full original
output still requires its independent geometric/index/bulk supplier. -/
theorem fullIntervalLTOutput_of_originalInput
    (hInput : Input) : ClassicalRealization.FullIntervalLTOutput :=
  ClassicalRealization.fullIntervalLTOutput_of_actualGaussFour hInput.1.1

end KnotHolonomy.FullContracts20261013.EndpointIndexContracts.Task0306
