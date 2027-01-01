import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22PuncturedHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22PositiveDeck
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22FilledLoops
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22NativeLoopFilling
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapCyclicCover SourceCapCyclicMonodromy SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapCyclicFibers
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open Geometry.GG20 Geometry.GG22

structure GG22FilledData (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : Prop where
  original_equiv : ∃ h, h=actualFilledBoundaryEquiv x d
  original_homeomorph : ∃ h, h=actualFilledBoundaryHomeomorph x d
  equiv_projection : ∀ n a, (actualFilledBoundaryEquiv x d n a).val.2=actualBoundaryCoverProjection x d n a
  not_branch : ∀ n (a : ActualFilledPuncturedBoundary x d n), a.val.1∉range (capBranchInclusion x d n)
  actual_projection : ∀ n (a : ActualFilledPuncturedBoundary x d n), actualFilledPuncturedProjection x d n a=a.val.2
  multiple : ∀ n (a : ActualFilledPuncturedBoundary x d n) (gamma : Path a a),
    ∃ k : ℤ, actualFilledProjectedLinking x d n a gamma=(n:ℤ)*k

def GG22FilledData.ofOriginal (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : GG22FilledData x d where
  original_equiv := ⟨actualFilledBoundaryEquiv x d,rfl⟩
  original_homeomorph := ⟨actualFilledBoundaryHomeomorph x d,rfl⟩
  equiv_projection := actualFilledBoundaryEquiv_projection x d
  not_branch := actualFilledBoundary_not_branch x d
  actual_projection := actualFilledPuncturedProjection_original x d
  multiple := actualFilledProjectedLinking_multiple x d

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG22FilledData.ofOriginal
