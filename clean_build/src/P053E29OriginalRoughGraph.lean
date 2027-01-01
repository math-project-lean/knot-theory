import KnotHolonomy.ContractRevision20261021.ASDLinearization
import KnotHolonomy.ContractRevision20261021.DomainSubmodules
import KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph

/-! Exact original whole-graph boundary recovered from the frozen P036
ActualRegularBackgroundDifference source.  These are its three literal
aliases, specialized to the already fixed revision objects.  The entire
operator D0 remains an input with the original Realizes witness; zero below
is the reference background one-form, not the operator.

No physical-to-I13 conjugacy is inferred from these aliases.  Such an
identification must retain the same entire D0 and its original graph. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalRoughGraph
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

abbrev actualGraphSource :=
  revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order

abbrev actualGraphTarget :=
  revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order

abbrev actualGraphRealizes (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :=
  KnotHolonomy.ContractRevision20261021.ASDLinearization.Realizes
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint S.order S.weight a
    (actualGraphSource S) (actualGraphTarget S) D0

theorem actualGraphRealizes_literal (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualGraphRealizes S a D0 ↔
      KnotHolonomy.ContractRevision20261021.ASDLinearization.Realizes
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order S.weight a
        (actualGraphSource S) (actualGraphTarget S) D0 := Iff.rfl

#check actualGraphSource
#check actualGraphTarget
#check actualGraphRealizes
#print axioms actualGraphSource
#print axioms actualGraphTarget
#print axioms actualGraphRealizes
#print axioms actualGraphRealizes_literal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalRoughGraph
