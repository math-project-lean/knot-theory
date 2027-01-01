import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30WholeVOriginalSectionSignedReadback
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
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open SourceCurtainPolarNeighborhood
open SourceCurtainSlitBaseRetraction
variable (n : ℕ) (hn : 0<n) (j : Fin n)
def originalPieceToU : C(↥(filledSheetPiece x d n hn j ∩ originalWholeV x d n), slitOpenPart x d n) :=
  ContinuousMap.inclusion (fun {z} hz => by
    rw [←wholePiecesUnion x d n hn]; exact mem_iUnion.mpr ⟨j,hz.1⟩)
def sectionInU : C(CapSurface x,slitOpenPart x d n) :=
  (originalPieceToU x d n hn j).comp (sectionOnPiece x d n hn j)
theorem sectionInU_zero : H1Functor.map (TopCat.ofHom (sectionInU x d n hn j)) = 0 :=
  (trueSlitOpenHigherZero x d n rationalCoefficient 1 (by decide)).eq_of_tgt _ _
theorem originalTwoPhysicalBandImages (i : Fin 2) :
    (H1Functor.map (TopCat.ofHom (wholeVEndpoint x d n))).hom
      ((H1Functor.map (TopCat.ofHom (sectionInV x d n hn j))).hom
        (loopClass (currentOriginalOrderedSurfaceLoop x i))) = currentOriginalOrderedSurfaceBasis x i ∧
    (H1Functor.map (TopCat.ofHom (sectionInU x d n hn j))).hom
        (loopClass (currentOriginalOrderedSurfaceLoop x i)) = 0 := by
  constructor
  · rw [currentOriginalOrderedSurfaceBasis_actual_loop]
    exact congrArg (fun g : H1Object (CapSurface x) ⟶ H1Object (CapSurface x) =>
      g.hom (loopClass (currentOriginalOrderedSurfaceLoop x i))) (actualH1SectionInV_recovers_original x d n hn j)
  · rw [sectionInU_zero];rfl
#print axioms originalTwoPhysicalBandImages
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
