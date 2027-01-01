import KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
import KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

/-! Exact original cutoff core and raw jet map aliases from the V001
SourceNativeCutoffCompletion source. No rescaling is inserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
namespace KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
abbrev CutoffCoreInput (p k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
abbrev cutoffJetMap (p k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
#print axioms cutoffJetMap
end KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion
