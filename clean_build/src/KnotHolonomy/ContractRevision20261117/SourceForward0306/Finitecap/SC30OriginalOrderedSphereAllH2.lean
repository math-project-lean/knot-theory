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
open CurrentSphereInterpolation
/-- An equality of maps on the whole of original rational singular H₂, as opposed
to agreement on an unspecified generator. The signed adjacent map is evaluated
after the actual Mayer–Vietoris/retained circle coordinate. -/
theorem physicalSphereAllH2 :
    HomologicalComplex.homologyMap (chainMap (currentArchiveFormulaSphere x d n hn w hw h j i)) 2 =
      historicalCircleCoordinateOnSphere.hom ≫ currentInteriorAdjacentClass x d n hn
        (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
        (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i) := by
  letI := currentSphereMembraneClass_isIso
  apply (cancel_epi sphereMembraneClass).1
  rw [← Category.assoc,historicalCircleCoordinateOnSphere_positive,Category.id_comp]
  exact (sphereMembraneClass_eq_of_homotopy (currentArchiveFormulaSphereHomotopy x d n hn w hw h j i)).trans
    (currentOrderedInteriorSphere_signed_class x d n hn j i)
#print axioms physicalSphereAllH2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
