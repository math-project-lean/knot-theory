import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30OriginalOverlapRetractsToCapSurface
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
open SourceCurtainBaseHomotopy
variable (n : ℕ) (hn : 0<n) (j : Fin n)
def wholeVEndpoint : C(originalWholeV x d n,CapSurface x) :=
  (curtainEndpointParameter x d).comp
    ⟨fun v => ⟨capBranchedProjection x d n v.val,v.property⟩,
     ((capBranchedProjection_continuous x d n).comp continuous_subtype_val).subtype_mk _⟩
def sectionOnPiece : C(CapSurface x,↥(filledSheetPiece x d n hn j ∩ originalWholeV x d n)) :=
  ((actualOverlapPieceHomeomorph x d n hn j).toHomotopyEquiv.toFun.comp
    (originalWToSlitBase x d).symm.toHomotopyEquiv.toFun).comp (curtainSlitSection x d)
def sectionInV : C(CapSurface x,originalWholeV x d n) :=
  (ContinuousMap.inclusion inter_subset_right).comp (sectionOnPiece x d n hn j)
theorem wholeVEndpoint_section : (wholeVEndpoint x d n).comp (sectionInV x d n hn j) =
    ContinuousMap.id (CapSurface x) := by
  ext p
  let a := (originalWToSlitBase x d).symm (curtainSlitSection x d p)
  have he := congrFun (wholeSlitSheet_projects x d n (currentNumberedRadialSheet x d n hn j)) a.val
  have eq : (⟨capBranchedProjection x d n (sectionInV x d n hn j p).val,
      (sectionInV x d n hn j p).property⟩ : curtainBallNeighborhood x d) =
      (curtainSlitSection x d p).val := by
    apply Subtype.ext
    exact congrArg (fun b : SourceCapComplement x d => b.val) he
  exact (congrArg (curtainEndpointParameter x d) eq).trans (curtainSlitRetraction_section x d p)
theorem actualH1SectionInV_recovers_original : H1Functor.map (TopCat.ofHom (sectionInV x d n hn j)) ≫
    H1Functor.map (TopCat.ofHom (wholeVEndpoint x d n)) = 𝟙 (H1Object (CapSurface x)) := by
  rw [←Functor.map_comp]
  change H1Functor.map (TopCat.ofHom ((wholeVEndpoint x d n).comp (sectionInV x d n hn j))) = _
  rw [wholeVEndpoint_section]
  exact H1Functor.map_id _
#print axioms actualH1SectionInV_recovers_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
