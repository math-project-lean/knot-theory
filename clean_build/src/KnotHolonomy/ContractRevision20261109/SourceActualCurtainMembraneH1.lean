import KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneCoordinates

/-! The actual physical membrane boundary in the genuine product homology.
The same middle-loop map and the radius-1/3 sheet section induce exactly
the same H1 map. This is the actual caller for finite-sheet coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceActualCapMembraneCycle
open SourceCurtainOverlapSheets SourceCurtainOverlapEquiv
open SourceActualCapH2Kernel SourceActualCurtainMembraneBoundary SourceActualCurtainMembraneCoordinates

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def curtainOverlapProductH1Iso :
    H1Object (CurtainOverlap x d n) ≅ H1Object (CapSlitCoverFiber x d n × CapSurface x) :=
  homotopyEquivH1Iso (curtainOverlapSurfaceEquiv x d n)

theorem curtainMiddle_H1_product (hn : 0<n) (e : CapSlitCoverFiber x d n) :
    H1Functor.map (TopCat.ofHom (curtainMiddleMap x d n hn e)) ≫
      (curtainOverlapProductH1Iso x d n).hom=
        H1Functor.map (TopCat.ofHom (curtainProductSheet x d n e)) := by
  change H1Functor.map (TopCat.ofHom (curtainMiddleMap x d n hn e)) ≫
    H1Functor.map (TopCat.ofHom (curtainOverlapSurfaceEquiv x d n).toFun)=_
  rw [←H1Functor.map_comp]
  exact congrArg (fun f : C(CapSurface x,CapSlitCoverFiber x d n × CapSurface x)=>
    H1Functor.map (TopCat.ofHom f)) (curtainOverlapSurfaceEquiv_middle_comp x d n hn e)

theorem curtainSection_H1_product (e : CapSlitCoverFiber x d n) :
    H1Functor.map (TopCat.ofHom (curtainOverlapSheetSection x d n e)) ≫
      (curtainOverlapProductH1Iso x d n).hom=
        H1Functor.map (TopCat.ofHom (curtainProductSheet x d n e)) := by
  change H1Functor.map (TopCat.ofHom (curtainOverlapSheetSection x d n e)) ≫
    H1Functor.map (TopCat.ofHom (curtainOverlapSurfaceEquiv x d n).toFun)=_
  rw [←H1Functor.map_comp]
  exact congrArg (fun f : C(CapSurface x,CapSlitCoverFiber x d n × CapSurface x)=>
    H1Functor.map (TopCat.ofHom f)) (curtainOverlapSurfaceEquiv_section_comp x d n e)

theorem curtainMiddle_H1_eq_section (hn : 0<n) (e : CapSlitCoverFiber x d n) :
    H1Functor.map (TopCat.ofHom (curtainMiddleMap x d n hn e))=
      H1Functor.map (TopCat.ofHom (curtainOverlapSheetSection x d n e)) := by
  apply (cancel_mono (curtainOverlapProductH1Iso x d n).hom).mp
  exact (curtainMiddle_H1_product x d n hn e).trans (curtainSection_H1_product x d n e).symm

theorem actualCurtainMembrane_boundary_product (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (gamma : Path p p) :
    (capMembraneDifferenceClass x d n hn e f gamma ≫ actualCapBoundary x d n) ≫
      (curtainOverlapProductH1Iso x d n).hom=
        loopClassMap gamma ≫ H1Functor.map (TopCat.ofHom (curtainProductSheet x d n f))-
        loopClassMap gamma ≫ H1Functor.map (TopCat.ofHom (curtainProductSheet x d n e)) := by
  rw [actualCurtainMembrane_boundary,Preadditive.sub_comp,
    ←loopClassMap_map (curtainMiddleMap x d n hn f),
    ←loopClassMap_map (curtainMiddleMap x d n hn e),
    Category.assoc,Category.assoc,curtainMiddle_H1_product,curtainMiddle_H1_product]

#print axioms curtainMiddle_H1_eq_section
#print axioms actualCurtainMembrane_boundary_product
end KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneH1
