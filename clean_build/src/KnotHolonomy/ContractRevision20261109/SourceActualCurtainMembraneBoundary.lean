import KnotHolonomy.ContractRevision20261109.SourceActualCapH2Kernel
import KnotHolonomy.ContractRevision20261109.SourceCurtainRadialReadback
import KnotHolonomy.ContractRevision20261109.SourceActualCapMayerVietorisBoundary

/-! The original physical membrane's actual MV boundary, now with the genuine
whole-curtain V and ONE internally selected time before every sheet and loop.
The V-side of every original middle loop retracts to its SAME cap loop.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneBoundary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCapSlitSheets SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapRadialFilledExtension SourceActualCapMembraneCycle
open SourceCapFilledSlitHomology SourceCapRadialTerminalTube SourceActualCapOpenMembrane
open SourceActualCapMayerVietorisBoundary SourceActualCapH2Kernel
open SourceCurtainFilledOpenCover SourceCurtainFilledHomotopy SourceCurtainRadialReadback

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def curtainCommonTerminalTime : unitInterval :=
  (actual_radial_common_terminal_interval x d n hn (curtainFilledNeighborhood x d n)
    (curtainFilledNeighborhood_isOpen x d n) (curtainFilledNeighborhood_contains_axis x d n)).choose

theorem curtainCommonTerminalTime_pos : 0<(curtainCommonTerminalTime x d n hn).val :=
  (actual_radial_common_terminal_interval x d n hn (curtainFilledNeighborhood x d n)
    (curtainFilledNeighborhood_isOpen x d n) (curtainFilledNeighborhood_contains_axis x d n)).choose_spec.1

theorem curtainCommonTerminalTime_lt_one : (curtainCommonTerminalTime x d n hn).val<1 :=
  (actual_radial_common_terminal_interval x d n hn (curtainFilledNeighborhood x d n)
    (curtainFilledNeighborhood_isOpen x d n) (curtainFilledNeighborhood_contains_axis x d n)).choose_spec.2.1

theorem curtainCommonTerminalCondition : CapTerminalCondition x d n hn
    (curtainFilledNeighborhood x d n) (curtainCommonTerminalTime x d n hn) :=
  (actual_radial_common_terminal_interval x d n hn (curtainFilledNeighborhood x d n)
    (curtainFilledNeighborhood_isOpen x d n) (curtainFilledNeighborhood_contains_axis x d n)).choose_spec.2.2

def curtainMiddleMap (e : CapSlitCoverFiber x d n) :
    C(CapSurface x,↥(capFilledSlitSet x d n ∩ curtainFilledNeighborhood x d n)) :=
  capMiddleMap x d n hn e (curtainFilledNeighborhood x d n) (curtainCommonTerminalTime x d n hn)
    (curtainCommonTerminalTime_lt_one x d n hn) (curtainCommonTerminalCondition x d n hn)

def curtainOverlapIntoV :
    C(↥(capFilledSlitSet x d n ∩ curtainFilledNeighborhood x d n),curtainFilledNeighborhood x d n) :=
  ContinuousMap.inclusion inter_subset_right

theorem curtainMiddleMap_retraction (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    curtainFilledRetraction x d n (curtainOverlapIntoV x d n (curtainMiddleMap x d n hn e p))=p := by
  apply curtainFilledRetraction_original_ray x d n p
    ((curtainCommonTerminalTime x d n hn).val*capRadialScale x d p)
    (mul_pos (curtainCommonTerminalTime_pos x d n hn) (capRadialScale_pos x d p))
  change (capBranchedProjection x d n
    (capRadialFilledMap x d n hn e (p,curtainCommonTerminalTime x d n hn))).val=_
  rw [capRadialFilledMap_projection]
  change (curtainCommonTerminalTime x d n hn).val • (sourceCap x d).map p=_
  rw [(sourceCap x d).formula]
  change (curtainCommonTerminalTime x d n hn).val •
    (capRadialScale x d p • (sourceCapSphereEmbedding x d p:E4))=_
  rw [smul_smul]

theorem curtainMiddleMap_retraction_comp (e : CapSlitCoverFiber x d n) :
    (curtainFilledRetraction x d n).comp
      ((curtainOverlapIntoV x d n).comp (curtainMiddleMap x d n hn e))=
        ContinuousMap.id (CapSurface x) := by
  apply ContinuousMap.ext
  exact curtainMiddleMap_retraction x d n hn e

theorem actualCurtainMembrane_boundary (e f : CapSlitCoverFiber x d n)
    {p : CapSurface x} (gamma : Path p p) :
    capMembraneDifferenceClass x d n hn e f gamma ≫ actualCapBoundary x d n=
      loopClassMap (gamma.map (curtainMiddleMap x d n hn f).continuous)-
      loopClassMap (gamma.map (curtainMiddleMap x d n hn e).continuous) :=
  capMembraneDifference_actual_boundary x d n hn (curtainFilledNeighborhood x d n)
    (curtainCommonTerminalTime x d n hn) (curtainCommonTerminalTime_lt_one x d n hn)
    (curtainCommonTerminalCondition x d n hn) (curtainFilledNeighborhood_isOpen x d n)
    (curtainFilledNeighborhood_cover x d n) (curtainFilledNeighborhood_contains_axis x d n)
    e f gamma

#print axioms curtainCommonTerminalCondition
#print axioms curtainMiddleMap_retraction_comp
#print axioms actualCurtainMembrane_boundary
end KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneBoundary
