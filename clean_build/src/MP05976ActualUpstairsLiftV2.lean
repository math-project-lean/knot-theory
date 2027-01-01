import MP05976ActualInitialSheetV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceCapAngularNormalBox SourceActualCapSlitSheets SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open MP05970
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
variable (n : ℕ) (e : CapSlitCoverFiber x d n)
/-- Jointly continuous lift by the original genuine covering, with the original
angular body tip in the explicitly retained original sheet e as initial map. -/
def actualUpstairsStrip : C(unitInterval × CapInteriorCore x d, CapCyclicComplementCover x d n) :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy
    (actualBaseStrip x d a ha haw) (originalInitialSheet x d a ha haw n e)
    (originalInitialSheet_projection x d a ha haw n e)

theorem actualUpstairsStrip_projection (q : unitInterval × CapInteriorCore x d) :
    capCyclicCoverProjection x d n (actualUpstairsStrip x d a ha haw n e q) =
      actualBaseStrip x d a ha haw q :=
  congr_fun ((capCyclicCoverProjection_isCovering x d n).liftHomotopy_lifts
    (actualBaseStrip x d a ha haw) (originalInitialSheet x d a ha haw n e)
    (originalInitialSheet_projection x d a ha haw n e)) q

theorem actualUpstairsStrip_zero (p : CapInteriorCore x d) :
    actualUpstairsStrip x d a ha haw n e (0,p) = originalInitialSheet x d a ha haw n e p :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy_zero
    (actualBaseStrip x d a ha haw) (originalInitialSheet x d a ha haw n e)
    (originalInitialSheet_projection x d a ha haw n e) p

def actualFullUpstairsStrip : C(unitInterval × CapInteriorCore x d,CapFilledCarrier x d n) :=
  (⟨capCoverInclusion x d n,capCoverInclusion_continuous x d n⟩ :
    C(CapCyclicComplementCover x d n,CapFilledCarrier x d n)).comp
    (actualUpstairsStrip x d a ha haw n e)

theorem actualFullUpstairsStrip_projection (q : unitInterval × CapInteriorCore x d) :
    (capBranchedProjection x d n (actualFullUpstairsStrip x d a ha haw n e q)).val =
      (actualBaseStrip x d a ha haw q).val.val :=
  congrArg (fun z : SourceCapComplement x d => z.val.val)
    (actualUpstairsStrip_projection x d a ha haw n e q)

theorem actualFullUpstairsStrip_originalBodyTip (p : CapInteriorCore x d) :
    actualFullUpstairsStrip x d a ha haw n e (0,p) =
      actualAngularBodySheet x d a (original_ribbon_bound x d a ha haw) ha.ne' n e (p.val,1) := by
  change capCoverInclusion x d n (actualUpstairsStrip x d a ha haw n e (0,p)) = _
  rw [actualUpstairsStrip_zero]
  rfl
#print axioms actualUpstairsStrip
#print axioms actualFullUpstairsStrip_originalBodyTip
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
