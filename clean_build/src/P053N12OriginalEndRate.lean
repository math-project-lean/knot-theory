import KnotHolonomy.ContractRevision20261020.PositiveWeights
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace KnotHolonomy.P043OriginalWeight
variable {reducible : Bool → Prop} {delta : Bool → ℝ}
def effectiveRate (side : Bool) : ℝ := by
  classical
  exact if reducible side then delta side else 0

end KnotHolonomy.P043OriginalWeight
