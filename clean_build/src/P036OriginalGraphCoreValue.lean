import KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
import KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

/-! Exact old CoreGraph membership determines every operator carrying
the same original Realizes witness. No operator is replaced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function
namespace KnotHolonomy.P036OriginalGraphCoreValue
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem value_of_coreGraph (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S a D0)
    (x : actualGraphSource S) (y : actualGraphTarget S)
    (hcore : (x.val,y.val) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order S.weight a) : D0 x = y := by
  have hc : (x.val,y.val) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order S.weight a := subset_closure hcore
  rw [← hD0.2.2.2.2] at hc
  obtain ⟨z,hz⟩ := hc
  have hx : z = x := Subtype.ext (congrArg Prod.fst hz)
  subst z
  exact Subtype.ext (congrArg Prod.snd hz)

#print axioms value_of_coreGraph
end KnotHolonomy.P036OriginalGraphCoreValue
