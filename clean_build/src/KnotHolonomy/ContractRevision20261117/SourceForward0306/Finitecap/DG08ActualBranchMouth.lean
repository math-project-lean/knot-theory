import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapPunctureDensity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualInteriorPrismHomology
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Metric CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapContractibleCharts
open SourceActualCapLocalNativeTube SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapInteriorModel GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

/-- The mouth on the current original branched carrier is continuous on the
full SOURCE surface, independently of an imported radial membrane. -/
theorem actualBranchMouth_continuous : Continuous (capBranchInclusion x d n) := by
  rw [continuous_iff_continuousAt]
  intro p
  let V := capContractibleChart x d p
  let Q : C(V,CapFilledCarrier x d n) :=
    ⟨fun u => capFullChartMap x d n p
      (u,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩),
      (capFullChartMap_continuous x d n p).comp (continuous_id.prodMk continuous_const)⟩
  have h : ContinuousOn (capBranchInclusion x d n) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert Q.continuous using 1
    funext u
    exact (capFullChartMap_axis x d n p u).symm
  exact h.continuousAt
    ((capContractibleChart_isOpen x d p).mem_nhds (capContractibleChart_self x d p))

def actualBranchMouth : C(CapSurface x,CapFilledCarrier x d n) :=
  ⟨capBranchInclusion x d n,actualBranchMouth_continuous x d n⟩

theorem actualBranchMouth_apply (p : CapSurface x) :
    actualBranchMouth x d n p = capBranchInclusion x d n p := rfl

#print axioms actualBranchMouth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
