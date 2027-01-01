import KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneBoundary
import KnotHolonomy.ContractRevision20261109.SourceCurtainOverlapEquiv

/-! The SAME physical middle membrane has exactly the original slit-sheet
coordinate (e,p). The overlap retraction is literally the filled V retraction
after inclusion. No sheet-coordinate or sum-map hypothesis is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialMembrane SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapRadialFilledExtension
open SourceCapFilledSlitHomology SourceActualCapOpenMembrane
open SourceCurtainPolarNeighborhood SourceCurtainFilledOpenCover SourceCurtainFilledHomotopy
open SourceCurtainBaseHomotopy SourceCurtainSlitBaseRetraction
open SourceCurtainOverlapSheets SourceCurtainOverlapEquiv SourceActualCurtainMembraneBoundary

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

theorem curtainOverlap_base_readback (q : CurtainOverlap x d n) :
    (overlapInverseBase x d n q).val=
      curtainFilledBase x d n (curtainOverlapIntoV x d n q) := by
  apply Subtype.ext
  apply Subtype.ext
  exact overlapRawInverse_projection x d n q

theorem curtainOverlap_retraction_readback (q : CurtainOverlap x d n) :
    curtainOverlapRetraction x d n q=
      curtainFilledRetraction x d n (curtainOverlapIntoV x d n q) := by
  rw [curtainOverlapRetraction_value,curtainFilledRetraction_base,
    curtainOverlap_base_readback]

theorem curtainOverlap_retraction_comp :
    curtainOverlapRetraction x d n=
      (curtainFilledRetraction x d n).comp (curtainOverlapIntoV x d n) :=
  ContinuousMap.ext (curtainOverlap_retraction_readback x d n)

theorem curtainMiddleMap_sheet (hn : 0<n) (e : CapSlitCoverFiber x d n)
    (p : CapSurface x) :
    (overlapRawInverse x d n (curtainMiddleMap x d n hn e p)).1=e := by
  let a := curtainCommonTerminalTime x d n hn
  have ha : a.val<1 := curtainCommonTerminalTime_lt_one x d n hn
  let y := capRadialInteriorMap x d (p,⟨a.val,a.property.1,ha⟩)
  have hm : (⟨(curtainMiddleMap x d n hn e p).val,
      (curtainMiddleMap x d n hn e p).property.1⟩ : capFilledSlitSet x d n)=
        filledSlitProductHomeomorph x d n (e,y) := by
    apply Subtype.ext
    change capRadialFilled x d n e (p,a)=
      capCoverInclusion x d n (capSlitSheet x d n e y)
    rw [capRadialFilled_interior x d n e (p,a) ha]
    rfl
  change ((filledSlitProductHomeomorph x d n).symm
    ⟨(curtainMiddleMap x d n hn e p).val,
      (curtainMiddleMap x d n hn e p).property.1⟩).1=e
  rw [hm,(filledSlitProductHomeomorph x d n).symm_apply_apply]

theorem curtainOverlapSurfaceEquiv_middle (hn : 0<n)
    (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    curtainOverlapSurfaceEquiv x d n (curtainMiddleMap x d n hn e p)=(e,p) := by
  apply Prod.ext
  · exact curtainMiddleMap_sheet x d n hn e p
  · change curtainOverlapRetraction x d n (curtainMiddleMap x d n hn e p)=p
    exact (curtainOverlap_retraction_readback x d n (curtainMiddleMap x d n hn e p)).trans
      (curtainMiddleMap_retraction x d n hn e p)

def curtainProductSheet (e : CapSlitCoverFiber x d n) :
    C(CapSurface x,CapSlitCoverFiber x d n × CapSurface x) :=
  ⟨fun p=>(e,p),continuous_const.prodMk continuous_id⟩

theorem curtainOverlapSurfaceEquiv_middle_comp (hn : 0<n)
    (e : CapSlitCoverFiber x d n) :
    (curtainOverlapSurfaceEquiv x d n).toFun.comp (curtainMiddleMap x d n hn e)=
      curtainProductSheet x d n e :=
  ContinuousMap.ext (curtainOverlapSurfaceEquiv_middle x d n hn e)

theorem curtainOverlapSurfaceEquiv_section_comp (e : CapSlitCoverFiber x d n) :
    (curtainOverlapSurfaceEquiv x d n).toFun.comp (curtainOverlapSheetSection x d n e)=
      curtainProductSheet x d n e :=
  ContinuousMap.ext (curtainOverlapSheetSection_coordinate x d n e)

#print axioms curtainOverlap_retraction_comp
#print axioms curtainOverlapSurfaceEquiv_middle_comp
end KnotHolonomy.ContractRevision20261109.SourceActualCurtainMembraneCoordinates
