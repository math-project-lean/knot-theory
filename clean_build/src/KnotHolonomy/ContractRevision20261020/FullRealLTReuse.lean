import KnotHolonomy.ContractRevision20261020.Task0306
import KnotHolonomy.ProofPlan.W03_06.FullRealLTProof

/-! Optional logical reuse of the retained original full-real LT supplier.
The only remaining supplier below is the revised geometric/index/physical
comparison. This module proves no new LT or four-dimensional theorem. -/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261020.EndpointIndexContracts.Task0306
universe u

/-- Reuse the preserved full-real LT proof at exactly the original input. -/
theorem fullIntervalLTOutput_of_input (hInput : Input) :
    KnotHolonomy.FullContracts20261013.ClassicalRealization.FullIntervalLTOutput :=
  KnotHolonomy.FullContracts20261013.EndpointIndexContracts.Task0306.fullIntervalLTOutput_of_originalInput
    hInput

/-- Conditional assembly, not a proof of the geometric supplier. -/
theorem fullContract_of_geometricIncoming
    (hGeometry : Input → GeometricIncomingNormalizationOutput.{u}) :
    FullContract.{u} := by
  intro hInput
  exact fullOutput_of_fullInterval_and_geometric
    (fullIntervalLTOutput_of_input hInput) (hGeometry hInput)

/-- Exact remaining goal after the retained LT supplier is reused. This is
an equivalence of theorem goals, not an additional input assumption. -/
theorem fullContract_iff_geometricIncoming :
    FullContract.{u} ↔ (Input → GeometricIncomingNormalizationOutput.{u}) := by
  constructor
  · intro h hInput
    exact (h hInput).1.2
  · exact fullContract_of_geometricIncoming

end KnotHolonomy.ContractRevision20261020.EndpointIndexContracts.Task0306
