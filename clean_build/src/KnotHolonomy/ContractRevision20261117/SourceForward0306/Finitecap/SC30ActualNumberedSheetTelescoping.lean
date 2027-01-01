import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30SphereMVOriginalPositiveCoordinate
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CompactTracePositivePrism
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (j : Fin n) (i : Fin 2)
variable (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
open scoped BigOperators
variable (L : C(Circle,ActualInteriorMouthSource x d))
theorem physicalSheetDifference_add (a b c : CurrentRadialOriginFiber x d n) :
    currentInteriorAdjacentClass x d n hn a b L +
    currentInteriorAdjacentClass x d n hn b c L = currentInteriorAdjacentClass x d n hn a c L := by
  have hc : currentInteriorAdjacentCycle x d n hn a b L +
      currentInteriorAdjacentCycle x d n hn b c L = currentInteriorAdjacentCycle x d n hn a c L := by
    apply (cancel_mono ((chainComplexQ (ActualCapInterior x d n hn)).iCycles 2)).mp
    rw [Preadditive.add_comp, currentInteriorAdjacentCycle_iCycles,currentInteriorAdjacentCycle_iCycles,
      currentInteriorAdjacentCycle_iCycles]
    abel
  unfold currentInteriorAdjacentClass
  rw [← Preadditive.add_comp,hc]
def orderedSheetAt (k : ℕ) : CurrentRadialOriginFiber x d n :=
  currentNumberedRadialSheet x d n hn ⟨min k (n-1),by omega⟩
theorem sheetPrefixPositive (k : ℕ) :
    (∑ t ∈ Finset.range k, currentInteriorAdjacentClass x d n hn
      (orderedSheetAt x d n hn t) (orderedSheetAt x d n hn (t+1)) L) =
      currentInteriorAdjacentClass x d n hn (orderedSheetAt x d n hn 0) (orderedSheetAt x d n hn k) L := by
  induction k with
  | zero => simp [currentInteriorAdjacentClass_diagonal]
  | succ k ih => rw [Finset.sum_range_succ,ih,physicalSheetDifference_add]

/-- All genuine ordered membrane differences on the actual sheets are differences
of prefix sums of positive adjacent spheres. No independence or exhaustivity of H₂ is assumed. -/
theorem originalAllSheetDifferences (a b : Fin n) :
    currentInteriorAdjacentClass x d n hn
      (currentNumberedRadialSheet x d n hn a) (currentNumberedRadialSheet x d n hn b) L =
    (∑ t ∈ Finset.range b.val,currentInteriorAdjacentClass x d n hn
      (orderedSheetAt x d n hn t) (orderedSheetAt x d n hn (t+1)) L) -
    (∑ t ∈ Finset.range a.val,currentInteriorAdjacentClass x d n hn
      (orderedSheetAt x d n hn t) (orderedSheetAt x d n hn (t+1)) L) := by
  rw [sheetPrefixPositive,sheetPrefixPositive]
  have eqat (c : Fin n) : orderedSheetAt x d n hn c.val = currentNumberedRadialSheet x d n hn c := by
    unfold orderedSheetAt
    congr 1
    exact Fin.ext (min_eq_left (by omega))
  rw [eqat a,eqat b]
  have hh := physicalSheetDifference_add x d n hn L (orderedSheetAt x d n hn 0)
    (currentNumberedRadialSheet x d n hn a) (currentNumberedRadialSheet x d n hn b)
  rw [← hh]; abel
#print axioms originalAllSheetDifferences
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
