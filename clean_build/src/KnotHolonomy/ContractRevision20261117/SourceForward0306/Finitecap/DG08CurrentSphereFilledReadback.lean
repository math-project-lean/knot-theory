import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereClass
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Topology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentFreeMembraneMap CurrentLoopCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (e f : CurrentRadialOriginFiber x d n) (L : C(Circle,ActualInteriorMouthSource x d))

def forgetActualInterior : C(ActualCapInterior x d n hn,CapFilledCarrier x d n) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- The complete actual cap receives the same signed chain, not just an
identified isomorphic copy of its homology. -/
theorem currentInteriorAdjacentCycle_filled_readback :
    (currentInteriorAdjacentCycle x d n hn e f L ≫
      HomologicalComplex.cyclesMap (chainMap (forgetActualInterior x d n hn)) 2) ≫
      (chainComplexQ (CapFilledCarrier x d n)).iCycles 2 =
    freeLoopMembrane
      (currentRadialCircleMap x d n hn f L |>.comp ((ContinuousMap.id unitInterval).prodMap positiveCircleParam))
      (capCoverInclusion x d n f.val) -
    freeLoopMembrane
      (currentRadialCircleMap x d n hn e L |>.comp ((ContinuousMap.id unitInterval).prodMap positiveCircleParam))
      (capCoverInclusion x d n e.val) := by
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc,
    currentInteriorAdjacentCycle_iCycles,Preadditive.sub_comp,freeLoopMembrane_map,freeLoopMembrane_map]
  rfl

theorem currentInteriorAdjacentCycle_diagonal :
    currentInteriorAdjacentCycle x d n hn e e L = 0 := by
  apply (cancel_mono ((chainComplexQ (ActualCapInterior x d n hn)).iCycles 2)).mp
  rw [currentInteriorAdjacentCycle_iCycles,sub_self,Limits.zero_comp]

theorem currentInteriorAdjacentClass_diagonal :
    currentInteriorAdjacentClass x d n hn e e L = 0 := by
  rw [currentInteriorAdjacentClass,currentInteriorAdjacentCycle_diagonal,Limits.zero_comp]

/-- Positive circular parametrization reads the given SOURCE path
pointwise, including its endpoints; no unbased representative replaced it. -/
theorem currentEquator_on_path {p : ActualInteriorMouthSource x d} (γ : Path p p)
    (t : unitInterval) :
    (currentInteriorEquatorLoop x d n hn (loopCircle γ) t).val =
      capBranchInclusion x d n (γ t).val := by
  change capBranchInclusion x d n (loopCircle γ (positiveCircleParam t)).val = _
  rw [loopCircle_param]

#print axioms currentInteriorAdjacentCycle_filled_readback
#print axioms currentInteriorAdjacentClass_diagonal
#print axioms currentEquator_on_path
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
