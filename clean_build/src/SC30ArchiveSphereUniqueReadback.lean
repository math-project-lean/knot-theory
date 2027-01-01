import SC30OrderedMembraneSignedReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30OriginalOrderedSphereAllH2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
open SC30OwnedSquareSubdivision SC30OwnedMembraneSplit SC30NativeSignedSmallCycle
open CategoryTheory.Limits AlgebraicTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
private abbrev n := p+1
private abbrev hn := Nat.zero_lt_succ p
private abbrev num := currentNumberedRadialSheet x d (n p) (hn p)
open CurrentSphereInterpolation
def archiveSphereFilledValue (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d) (k : Fin (n p)) (i : Fin 2) :=
    ((sphereMembraneClass ≫ HomologicalComplex.homologyMap (chainMap (currentArchiveFormulaSphere x d (n p) (hn p) w hw h k i)) 2) ≫
      HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d (n p) (hn p))) 2).hom (ULift.up (1:ℚ))
theorem archiveSphereFilledValue_eq (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d) (k : Fin (n p)) (i : Fin 2) :
    archiveSphereFilledValue x d p w hw h k i =
    sheetClassInFilled x d p (originalInteriorCircle x d i) (currentPreviousSheet (n p) k) k := by
  unfold archiveSphereFilledValue
  rw [physicalSphereAllH2,←Category.assoc,historicalCircleCoordinateOnSphere_positive,Category.id_comp]
  rfl
theorem archiveSphereUniqueBandReadback (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d) (k : Fin (n p)) (i : Fin 2) :
    (actualFilledCapH2Equiv x d p).symm (archiveSphereFilledValue x d p w hw h k i) =
      ⟨physicalAdjacentBandArray x d p k i, physicalAdjacentBandArray_balanced x d p k i⟩ := by
  rw [archiveSphereFilledValue_eq,←actualBalancedEquiv_recovers_named_membrane,LinearEquiv.symm_apply_apply]
#print axioms archiveSphereUniqueBandReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
