import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentInteriorSphere
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereCycle
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology Metric
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentFreeMembraneMap CurrentLoopCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (e f : CurrentRadialOriginFiber x d n)
variable (L : C(Circle,ActualInteriorMouthSource x d))

def currentInteriorRadialSquare :
    C(unitInterval × unitInterval,ActualCapInterior x d n hn) :=
  (currentInteriorRadialCircleMap x d n hn e L).comp
    ((ContinuousMap.id unitInterval).prodMap positiveCircleParam)

def currentInteriorEquatorLoop :
    Path (currentInteriorEquator x d n hn L 1) (currentInteriorEquator x d n hn L 1) where
  toFun t := currentInteriorEquator x d n hn L (positiveCircleParam t)
  continuous_toFun := (currentInteriorEquator x d n hn L).continuous.comp positiveCircleParam.continuous
  source' := by rw [positiveCircleParam_zero]
  target' := by rw [positiveCircleParam_one]

theorem currentInteriorRadialSquare_zero (t : unitInterval) :
    currentInteriorRadialSquare x d n hn e L (0,t)=currentInteriorPole x d n hn e L :=
  currentInteriorRadialCircleMap_zero x d n hn e L _

theorem currentInteriorRadialSquare_one (t : unitInterval) :
    currentInteriorRadialSquare x d n hn e L (1,t)=currentInteriorEquatorLoop x d n hn L t :=
  currentInteriorRadialCircleMap_one x d n hn e L _

theorem currentInteriorRadialSquare_side (t : unitInterval) :
    currentInteriorRadialSquare x d n hn e L (t,0)=currentInteriorRadialSquare x d n hn e L (t,1) := by
  change currentInteriorRadialCircleMap x d n hn e L (t,positiveCircleParam 0) =
    currentInteriorRadialCircleMap x d n hn e L (t,positiveCircleParam 1)
  rw [positiveCircleParam_zero,positiveCircleParam_one]

/-- Literal cycle with orientation M_f - M_e, relative to the common
branch equator, in the actual interior rather than a replacement carrier. -/
def currentInteriorAdjacentCycle :
    rationalCoefficient ⟶ (chainComplexQ (ActualCapInterior x d n hn)).cycles 2 :=
  freeMembraneDifferenceCycle
    (currentInteriorRadialSquare x d n hn e L) (currentInteriorRadialSquare x d n hn f L)
    (currentInteriorPole x d n hn e L) (currentInteriorPole x d n hn f L)
    (currentInteriorEquatorLoop x d n hn L)
    (currentInteriorRadialSquare_zero x d n hn e L)
    (currentInteriorRadialSquare_one x d n hn e L)
    (currentInteriorRadialSquare_side x d n hn e L)
    (currentInteriorRadialSquare_zero x d n hn f L)
    (currentInteriorRadialSquare_one x d n hn f L)
    (currentInteriorRadialSquare_side x d n hn f L)

theorem currentInteriorAdjacentCycle_iCycles :
    currentInteriorAdjacentCycle x d n hn e f L ≫
      (chainComplexQ (ActualCapInterior x d n hn)).iCycles 2 =
    freeLoopMembrane (currentInteriorRadialSquare x d n hn f L) (currentInteriorPole x d n hn f L) -
    freeLoopMembrane (currentInteriorRadialSquare x d n hn e L) (currentInteriorPole x d n hn e L) :=
  freeMembraneDifferenceCycle_iCycles _ _ _ _ (currentInteriorEquatorLoop x d n hn L) _ _ _ _ _ _

def currentInteriorAdjacentClass :
    rationalCoefficient ⟶ (chainComplexQ (ActualCapInterior x d n hn)).homology 2 :=
  currentInteriorAdjacentCycle x d n hn e f L ≫
    (chainComplexQ (ActualCapInterior x d n hn)).homologyπ 2

theorem currentInteriorSphere_northSquare :
    (currentInteriorRadialSphere x d n hn e f L).comp sphereNorthSquare =
      currentInteriorRadialSquare x d n hn f L := by
  apply ContinuousMap.ext
  intro q
  change currentInteriorRadialSphere x d n hn e f L
    (suspensionToSphere (northHalfTime q.1,positiveCircleParam q.2)) = _
  rw [currentInteriorRadialSphere_suspension]
  change ((currentInteriorRadialPath x d n hn f L).trans
    (currentInteriorRadialPath x d n hn e L).symm) (northHalfTime q.1) (positiveCircleParam q.2) = _
  rw [path_trans_northHalf]
  rfl

theorem currentInteriorSphere_southSquare :
    (currentInteriorRadialSphere x d n hn e f L).comp sphereSouthSquare =
      currentInteriorRadialSquare x d n hn e L := by
  apply ContinuousMap.ext
  intro q
  change currentInteriorRadialSphere x d n hn e f L
    (suspensionToSphere (southHalfTime q.1,positiveCircleParam q.2)) = _
  rw [currentInteriorRadialSphere_suspension]
  change ((currentInteriorRadialPath x d n hn f L).trans
    (currentInteriorRadialPath x d n hn e L).symm) (southHalfTime q.1) (positiveCircleParam q.2) = _
  rw [path_trans_symm_southHalf]
  rfl

theorem currentInteriorSphere_cycle_pushforward :
    sphereMembraneCycle ≫ HomologicalComplex.cyclesMap
      (chainMap (currentInteriorRadialSphere x d n hn e f L)) 2 =
        currentInteriorAdjacentCycle x d n hn e f L := by
  apply (cancel_mono ((chainComplexQ (ActualCapInterior x d n hn)).iCycles 2)).mp
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc,
    sphereMembraneCycle_iCycles,currentInteriorAdjacentCycle_iCycles,
    Preadditive.sub_comp,freeLoopMembrane_map,freeLoopMembrane_map,
    currentInteriorSphere_northSquare,currentInteriorSphere_southSquare,
    currentInteriorRadialSphere_north,currentInteriorRadialSphere_south]

theorem currentInteriorSphere_class_pushforward :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (currentInteriorRadialSphere x d n hn e f L)) 2 =
        currentInteriorAdjacentClass x d n hn e f L := by
  unfold sphereMembraneClass currentInteriorAdjacentClass
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,
    currentInteriorSphere_cycle_pushforward]

#print axioms currentInteriorSphere_cycle_pushforward
#print axioms currentInteriorSphere_class_pushforward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
