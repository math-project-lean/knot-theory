import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08PhysicalPrismAndComplexPositiveClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OriginalFormulaFilledReadback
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
def historicalSignedSheetChain :=
  let L := currentArchiveFormulaCircle x d w hw h i
  let a := currentNumberedRadialSheet x d n hn (currentPreviousSheet n j)
  let b := currentNumberedRadialSheet x d n hn j
  (freeLoopMembrane ((originalFormulaRadialCircleMap x d n b hn L).comp
      ((ContinuousMap.id unitInterval).prodMap positiveCircleParam)) (capCoverInclusion x d n b.val) -
   freeLoopMembrane ((originalFormulaRadialCircleMap x d n a hn L).comp
      ((ContinuousMap.id unitInterval).prodMap positiveCircleParam)) (capCoverInclusion x d n a.val)).hom (ULift.up (1:ℚ))
theorem physicalFilledPrism_boundary {k : C(Sphere2,ActualCapInterior x d n hn)}
    (P : (currentArchiveFormulaSphere x d n hn w hw h j i).Homotopy k) :
    let A := chainMap (forgetActualInterior x d n hn)
    let F := chainComplexQ (CapFilledCarrier x d n)
    let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
    (F.d 3 2).hom ((A.f 3).hom (positiveSpherePrism P)) =
      (A.f 2).hom (((chainMap k).f 2).hom c) - historicalSignedSheetChain x d n hn j i w hw h := by
  let A := chainMap (forgetActualInterior x d n hn)
  let f := currentArchiveFormulaSphere x d n hn w hw h j i
  let F := chainComplexQ (CapFilledCarrier x d n)
  let T := chainComplexQ (ActualCapInterior x d n hn)
  let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
  have old := originalFormulaOrdered_filled_chain x d n hn w hw h j i
  simp only [Category.assoc,HomologicalComplex.cyclesMap_i,HomologicalComplex.cyclesMap_i_assoc] at old
  have rep := ConcreteCategory.congr_hom old (ULift.up (1:ℚ))
  change (A.f 2).hom (((chainMap f).f 2).hom c) = historicalSignedSheetChain x d n hn j i w hw h at rep
  have nat := ConcreteCategory.congr_hom (A.comm 3 2) (positiveSpherePrism P)
  change (F.d 3 2).hom ((A.f 3).hom _) = (A.f 2).hom ((T.d 3 2).hom _) at nat
  exact nat.trans ((congrArg (A.f 2).hom (positiveSpherePrism_boundary P)).trans (by rw [map_sub,rep]))
#print axioms physicalFilledPrism_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
