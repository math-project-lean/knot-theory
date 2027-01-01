import KnotHolonomy.ContractRevision20261109.SourceCurtainOverlapSheets

/-!
The SAME actual U intersection V has the homotopy type of the original
slit fibre times the SAME original SOURCE surface.  The map on each
component is the literal terminal-cap parameter, with no new supplier.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainOverlapEquiv
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCurtainBaseHomotopy SourceCurtainSlitBaseRetraction SourceCurtainOverlapSheets

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def curtainOverlapSurfaceEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (CurtainOverlap x d n)
      (CapSlitCoverFiber x d n × CapSurface x) :=
  (curtainOverlapSheetsHomeomorph x d n).symm.toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl (CapSlitCoverFiber x d n)).prodCongr
      (curtainSlitBaseHomotopyEquivCap x d))

theorem curtainOverlapSurfaceEquiv_value (n : ℕ) (q : CurtainOverlap x d n) :
    curtainOverlapSurfaceEquiv x d n q=
      ((overlapRawInverse x d n q).1,
        curtainSlitRetraction x d (overlapInverseBase x d n q)) := rfl

theorem curtainOverlapSurfaceEquiv_sheet (n : ℕ)
    (e : CapSlitCoverFiber x d n) (y : CurtainSlitBase x d) :
    curtainOverlapSurfaceEquiv x d n (curtainOverlapSheetsHomeomorph x d n (e,y))=
      (e,curtainSlitRetraction x d y) := by
  change (fun z : CapSlitCoverFiber x d n × CurtainSlitBase x d=>
    (z.1,curtainSlitRetraction x d z.2))
      ((curtainOverlapSheetsHomeomorph x d n).symm
        (curtainOverlapSheetsHomeomorph x d n (e,y)))=_
  rw [(curtainOverlapSheetsHomeomorph x d n).symm_apply_apply]

def curtainOverlapSheetSection (n : ℕ) (e : CapSlitCoverFiber x d n) :
    C(CapSurface x,CurtainOverlap x d n) :=
  ⟨fun p=>curtainOverlapSheetsHomeomorph x d n (e,curtainSlitSection x d p),
    (curtainOverlapSheetsHomeomorph x d n).continuous.comp
      (continuous_const.prodMk (curtainSlitSection x d).continuous)⟩

theorem curtainOverlapSheetSection_projection (n : ℕ)
    (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    (capBranchedProjection x d n (curtainOverlapSheetSection x d n e p).val).val=
      (1/3:ℝ) • (sourceCapSphereEmbedding x d p:E4) :=
  curtainOverlapSheetsHomeomorph_projection x d n (e,curtainSlitSection x d p)

theorem curtainOverlapSheetSection_coordinate (n : ℕ)
    (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    curtainOverlapSurfaceEquiv x d n (curtainOverlapSheetSection x d n e p)=(e,p) := by
  change curtainOverlapSurfaceEquiv x d n
    (curtainOverlapSheetsHomeomorph x d n (e,curtainSlitSection x d p))=(e,p)
  rw [curtainOverlapSurfaceEquiv_sheet,curtainSlitRetraction_section]

def curtainOverlapRetraction (n : ℕ) : C(CurtainOverlap x d n,CapSurface x) :=
  ⟨fun q=>(curtainOverlapSurfaceEquiv x d n q).2,
    (curtainOverlapSurfaceEquiv x d n).toFun.continuous.snd⟩

theorem curtainOverlapRetraction_value (n : ℕ) (q : CurtainOverlap x d n) :
    curtainOverlapRetraction x d n q=
      curtainEndpointParameter x d (overlapInverseBase x d n q).val := rfl

theorem curtainOverlapRetraction_section (n : ℕ)
    (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    curtainOverlapRetraction x d n (curtainOverlapSheetSection x d n e p)=p :=
  congrArg Prod.snd (curtainOverlapSheetSection_coordinate x d n e p)

theorem curtainOverlap_components_card (n : ℕ) (hn : 0<n) :
    Nat.card (CapSlitCoverFiber x d n)=n :=
  capSlitSheet_index_card x d n hn

#print axioms curtainOverlapSurfaceEquiv
#print axioms curtainOverlapSheetSection_coordinate
#print axioms curtainOverlapRetraction_section
end KnotHolonomy.ContractRevision20261109.SourceCurtainOverlapEquiv
