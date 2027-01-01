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

def GG22AxisFillingFamily (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :=
  ∀ (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p),
    (actualAxisDiskMap x d n p u).Homotopy
      (ContinuousMap.const _ (capBranchInclusion x d n u.val))

def GG22NormalLoopFillingFamily (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :=
  ∀ (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p)
    (gamma : C(Circle,ball (0:E2) (capLocalNativeRadius x d))),
    ((actualAxisDiskMap x d n p u).comp gamma).Homotopy
      (ContinuousMap.const _ (capBranchInclusion x d n u.val))

structure GG22AxisData (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : Prop where
  original_axis_filling : ∃ h : GG22AxisFillingFamily x d, h=actualNativeAxisFilling x d
  original_loop_filling : ∃ h : GG22NormalLoopFillingFamily x d, h=actualNativeNormalLoopFilling x d
  axis_projection : ∀ (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p)
    (t : unitInterval) (v : ball (0:E2) (capLocalNativeRadius x d)),
    capBranchedProjection x d n (actualNativeAxisFilling x d n p u (t,v))=
      capLocalNativeTube x d p (capFullLocalProductCover x d n p
        (u,actualNormalDiskContraction (capLocalNativeRadius x d) t v))
  contraction_nonzero : ∀ (R : ℝ) (t : unitInterval), (t:ℝ)<1 →
    ∀ (v : ball (0:E2) R), v.val≠0 → (actualNormalDiskContraction R t v).val≠0
  loop_projection : ∀ (n : ℕ) (p : CapSurface x) (u : capContractibleChart x d p)
    (gamma : C(Circle,ball (0:E2) (capLocalNativeRadius x d))) (t : unitInterval) (v : Circle),
    capBranchedProjection x d n (actualNativeNormalLoopFilling x d n p u gamma (t,v))=
      capLocalNativeTube x d p (capFullLocalProductCover x d n p
        (u,actualNormalDiskContraction (capLocalNativeRadius x d) t (gamma v)))

def GG22AxisData.ofOriginal (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : GG22AxisData x d where
  original_axis_filling := ⟨actualNativeAxisFilling x d,rfl⟩
  original_loop_filling := ⟨actualNativeNormalLoopFilling x d,rfl⟩
  axis_projection := actualNativeAxisFilling_projection x d
  contraction_nonzero := actualNormalDiskContraction_nonzero
  loop_projection := actualNativeNormalLoopFilling_projection x d

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG22AxisData.ofOriginal
