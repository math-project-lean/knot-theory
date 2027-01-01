import MP05976Joint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceActualCurtainRibbonInjectivity SourceCapAngularMembrane SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapCyclicCover
open SourceActualCapSlitContraction SourceCapAngularNormalBox SourceCapAngularCone
open MP05970
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
include ha haw in
theorem original_ribbon_bound : ‖a‖≤curtainRibbonWidth x d := by
  rw [Real.norm_eq_abs,abs_of_pos ha]
  exact haw.trans (capAngularBoxWidth_ribbon x d)

def originalBodyTipSlit : C(CapInteriorCore x d,SourceCapSlit x d) :=
  (angularBody x d a (original_ribbon_bound x d a ha haw) ha.ne').comp
    ⟨fun p => (p.val,(1:unitInterval)),continuous_subtype_val.prodMk continuous_const⟩

def actualBaseStrip : C(unitInterval × CapInteriorCore x d,SourceCapComplement x d) :=
  (actualHalfStripBase x d a ha haw).comp ⟨Prod.swap,continuous_swap⟩

theorem actualBaseStrip_zero (p : CapInteriorCore x d) :
    actualBaseStrip x d a ha haw (0,p) = sourceCapSlitInclusion x d (originalBodyTipSlit x d a ha haw p) := by
  apply Subtype.ext
  apply Subtype.ext
  change capAngularNormalPoint x d p.val (halfCircleCoordinates a 0) =
    (angularBody x d a (original_ribbon_bound x d a ha haw) ha.ne' (p.val,1)).val
  rw [angularBody_actual]
  simp [halfCircleCoordinates,capAngularNormalPoint,angularRadialPoint]

variable (n : ℕ) (e : CapSlitCoverFiber x d n)
def originalInitialSheet : C(CapInteriorCore x d,CapCyclicComplementCover x d n) :=
  (capSlitSheet x d n e).comp (originalBodyTipSlit x d a ha haw)

theorem originalInitialSheet_projection (p : CapInteriorCore x d) :
    actualBaseStrip x d a ha haw (0,p) =
      capCyclicCoverProjection x d n (originalInitialSheet x d a ha haw n e p) :=
  (actualBaseStrip_zero x d a ha haw p).trans
    (congrFun (capSlitSheet_projection x d n e) (originalBodyTipSlit x d a ha haw p)).symm
#print axioms actualBaseStrip_zero
#print axioms originalInitialSheet_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
