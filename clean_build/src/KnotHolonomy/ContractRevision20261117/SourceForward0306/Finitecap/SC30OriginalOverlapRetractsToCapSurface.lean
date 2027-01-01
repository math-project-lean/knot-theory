import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30PhysicalOverlapPieceOverActualBase
import KnotHolonomy.ContractRevision20261109.SourceCurtainSlitBaseRetraction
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
def originalWToSlitBase : actualBaseW x d ≃ₜ CurtainSlitBase x d where
  toFun a := ⟨⟨⟨a.val.val,a.val.property.1⟩,a.property⟩,a.val.property.2⟩
  invFun a := ⟨⟨a.val.val.val,a.val.val.property,a.property⟩,a.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
def originalPieceCapEquiv (n : ℕ) (hn : 0<n) (j : Fin n) :
    ContinuousMap.HomotopyEquiv ↥(filledSheetPiece x d n hn j ∩ originalWholeV x d n) (CapSurface x) :=
  ((actualOverlapPieceHomeomorph x d n hn j).symm.trans (originalWToSlitBase x d)).toHomotopyEquiv.trans
    (curtainSlitBaseHomotopyEquivCap x d)
#print axioms originalWToSlitBase
#print axioms originalPieceCapEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
